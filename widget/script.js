// Keyword giveaway with a minimum-watchtime rule, for KickBot custom widgets.
//
// Streamer / moderator chat commands:
//   !gstart            open entries with the keyword from the settings
//   !gstart pizza      open entries with "pizza" as the keyword
//   !gclose            stop taking entries
//   !gpick             pick a winner (type it again to reroll)
//   !gend              end the giveaway and hide the widget
// The same actions are buttons under Actions on the widget's settings page.
//
// Watchtime: whenever a viewer types !watchtime (in a giveaway or not), BotRix and Kicklet
// answer in chat. The widget reads those answers and remembers each viewer's hours, so
// known viewers only type the keyword. Entrants it doesn't know yet get one reminder.

'use strict';

const $ = (id) => document.getElementById(id);
const S = () => kb.settings;

const WATCH_KEY = 'watch'; // minutes this widget counted itself (and hand edits)
const BOT_KEY = 'botwatch'; // minutes BotRix / Kicklet reported: { name: { b, k, at } }
const GA_KEY = 'giveaway';
const VIEWS = ['idle', 'open', 'closed', 'roll', 'win'];
const MAX_CHARS = 400000; // KickBot refuses a saved value over 512 KB
const HOURS_USER_COOLDOWN = 120000;
const HOURS_GLOBAL_GAP = 7000;
const PENDING_MS = 20000; // how long a !watchtime waits for a bot answer
const WATCH_BOTS = { botrix: 'b', kicklet: 'k' };
const OWN_SOURCE = 'Counted by this widget';

let watch = {};
let botWatch = {};
let ga = blankGiveaway();
const lastSeen = new Map(); // lower-case username -> time of their last chat message
const pendingChecks = []; // viewers who just typed !watchtime: { name, at, answered: { b, k } }
const hoursAsked = new Map();
let lastHoursReply = 0;
let rolling = false;
let rollToken = 0; // bumps when a draw is cancelled, so a stale draw can't announce
let watchTicks = 0;
let newestEntry = null;
const REMIND_GAP = 30000; // at most one reminder message every 30 s
const REMIND_MAX_NAMES = 10;
let remindQueue = []; // entrants with unknown hours waiting for a reminder: { k, n }
let reminded = new Set(); // reminded once per giveaway
let lastRemind = 0;

function blankGiveaway() {
  return { status: 'idle', keyword: '', entries: [], winners: [], winner: null, endsAt: 0, note: '' };
}

// ---------- helpers ----------

const norm = (s) => String(s ?? '').replace(/​/g, '').trim().replace(/\s+/g, ' ').toLowerCase();

function blocked() {
  return new Set(String(S().blocked || '').split(/[\s,]+/).map(norm).filter(Boolean));
}
function ownOnly() {
  return S().wt_source === OWN_SOURCE;
}
function watchCmd() {
  return norm(S().wt_cmd) || '!watchtime';
}
function minHours() {
  return S().enforce ? Math.max(0, Number(S().min_hours) || 0) : 0;
}
function botMinutes(k) {
  const r = botWatch[k];
  if (!r) return null;
  const src = S().wt_source;
  if (src === 'BotRix') return typeof r.b === 'number' ? r.b : null;
  if (src === 'Kicklet') return typeof r.k === 'number' ? r.k : null;
  const vals = [r.b, r.k].filter((v) => typeof v === 'number');
  return vals.length ? Math.max(...vals) : null;
}
// Hours used for the rule. A bot's number, or this widget's own count / a hand edit, whichever is higher.
function minutesOf(k) {
  const own = Number(watch[k]) || 0;
  if (ownOnly()) return own;
  const bot = botMinutes(k);
  return bot == null ? own : Math.max(bot, own);
}
function known(k) {
  return ownOnly() || botMinutes(k) != null || (Number(watch[k]) || 0) > 0;
}
function hoursOf(k) {
  return minutesOf(k) / 60;
}
function fmtHours(k) {
  return hoursOf(k).toFixed(1);
}
function isEligible(k) {
  return hoursOf(k) >= minHours();
}
function eligibleCount() {
  return ga.entries.filter((e) => isEligible(e.k)).length;
}
function matchesKeyword(text) {
  return text === ga.keyword || text.startsWith(ga.keyword + ' ');
}
function seedFrom(text) {
  let h = 2166136261;
  for (const c of String(text)) h = Math.imul(h ^ c.charCodeAt(0), 16777619);
  return h >>> 0;
}
function hexToRgba(hex, alpha) {
  let h = String(hex || '#002b21').replace('#', '');
  if (h.length === 3) h = h.split('').map((c) => c + c).join('');
  const n = parseInt(h, 16) || 0;
  return `rgba(${(n >> 16) & 255}, ${(n >> 8) & 255}, ${n & 255}, ${alpha})`;
}

async function say(text) {
  try {
    await kb.chat.send(text);
  } catch (e) {
    console.warn('Chat message not sent:', e && e.code);
  }
}

// ---------- reading BotRix / Kicklet answers ----------

const UNIT_MINUTES = { d: 1440, day: 1440, days: 1440, h: 60, hr: 60, hrs: 60, hour: 60, hours: 60, m: 1, min: 1, mins: 1, minute: 1, minutes: 1 };

// "14 h 55 min" -> 895, "2h 33m" -> 153, "1 day 3 hours" -> 1620. null when there is no time in the text.
function parseMinutes(text) {
  const re = /(\d+(?:\.\d+)?)\s*(days?|hours?|hrs?|minutes?|mins?|d|h|m)(?![a-z])/gi;
  let total = 0;
  let found = false;
  let m;
  while ((m = re.exec(text))) {
    total += parseFloat(m[1]) * UNIT_MINUTES[m[2].toLowerCase()];
    found = true;
  }
  return found ? Math.round(total) : null;
}

// Whose watchtime is this answer about? The message it replies to, else an @name in it,
// else the oldest viewer this bot hasn't answered yet. Each bot answers in order, so each
// bot keeps its own place in the queue.
function answerTarget(m, text, field) {
  const now = Date.now();
  while (pendingChecks.length && now - pendingChecks[0].at > PENDING_MS) pendingChecks.shift();
  const replyName = norm(m.reply && m.reply.user && m.reply.user.username);
  if (replyName && !(replyName in WATCH_BOTS)) return replyName;
  const at = /@([a-z0-9_]+)/i.exec(text);
  if (at && !(norm(at[1]) in WATCH_BOTS)) return norm(at[1]);
  const next = pendingChecks.find((p) => !p.answered[field]);
  return next ? next.name : null;
}

function readBotAnswer(sender, m) {
  const field = WATCH_BOTS[sender];
  const text = String(m.text || '').replace(/​/g, '');
  if (!/watch/i.test(text)) return; // some other bot message (followage, links ...)
  const k = answerTarget(m, text, field);
  if (!k) return;
  const mins = parseMinutes(text.replace(/@[a-z0-9_]+/gi, ' '));
  if (mins == null) return;

  const rec = botWatch[k] || {};
  rec[field] = mins;
  rec.at = Date.now();
  botWatch[k] = rec;
  const p = pendingChecks.find((q) => q.name === k && !q.answered[field]);
  if (p) p.answered[field] = true; // this bot has answered this check
  save(BOT_KEY);
  if (ga.status === 'open' || ga.status === 'closed') render();
}

// ---------- saving (throttled: KickBot limits saves per minute) ----------

const pendingSaves = new Set();
let saveTimer = null;

function save(key, now = false) {
  pendingSaves.add(key);
  if (now) return flush();
  if (!saveTimer) saveTimer = setTimeout(flush, 4000);
}

function flush() {
  clearTimeout(saveTimer);
  saveTimer = null;
  for (const key of pendingSaves) {
    let value = ga;
    if (key === WATCH_KEY) value = watch = trimMap(watch, (v) => Number(v) || 0);
    if (key === BOT_KEY) value = botWatch = trimMap(botWatch, (v) => (v && v.at) || 0);
    kb.store.set(key, value).catch((e) => console.warn('Save failed:', key, e && e.code));
  }
  pendingSaves.clear();
}

// Keeps a saved list under KickBot's size limit by dropping its lowest-ranked fifth.
function trimMap(map, rank) {
  if (JSON.stringify(map).length <= MAX_CHARS) return map;
  const sorted = Object.entries(map).sort((a, b) => rank(b[1]) - rank(a[1]));
  console.warn('A watchtime list got too big; dropped its oldest or smallest entries.');
  return Object.fromEntries(sorted.slice(0, Math.floor(sorted.length * 0.8)));
}

// ---------- giveaway actions ----------

function start(keyword) {
  // A second start while entries are open would wipe them: end the giveaway first.
  if (ga.status === 'open' || rolling) return;
  const kw = norm(keyword || S().keyword) || '!join';
  const mins = Number(S().duration_min) || 0;
  ga = blankGiveaway();
  ga.status = 'open';
  ga.keyword = kw;
  ga.endsAt = mins > 0 ? Date.now() + mins * 60000 : 0;
  newestEntry = null;
  save(GA_KEY, true);
  render();

  remindQueue = [];
  reminded = new Set();

  if (S().announce_start) {
    let msg = `Giveaway is open! Type ${kw} in chat to enter.`;
    const need = minHours();
    if (need > 0 && !ownOnly()) {
      msg += ` You need ${need}h of watchtime to win.`;
      if (kw !== watchCmd() && !S().remind_unknown) msg += ` If you've never typed ${watchCmd()}, type it once so your hours can be checked.`;
    } else if (need > 0) {
      msg += ` You need ${need}h of watchtime to win`;
      msg += S().hours_reply && S().hours_cmd ? `, type ${norm(S().hours_cmd)} to check yours.` : '.';
    }
    say(msg);
  }
}

function close() {
  if (ga.status !== 'open') return;
  ga.status = 'closed';
  ga.note = '';
  save(GA_KEY, true);
  render();
}

function enter(k, name) {
  if (blocked().has(k)) return;
  if (ga.entries.some((e) => e.k === k)) return;
  ga.entries.push({ k, n: name });
  newestEntry = k;
  if (needsReminder(k)) remindQueue.push({ k, n: name });
  save(GA_KEY);
  render();
}

// ---------- reminders for entrants the widget has no hours for ----------

function needsReminder(k) {
  return S().remind_unknown && minHours() > 0 && !ownOnly() && !known(k) &&
    ga.keyword !== watchCmd() && !reminded.has(k);
}

// One message tags everyone who entered with unknown hours since the last reminder.
function sendReminders() {
  if (ga.status !== 'open' && ga.status !== 'closed') { remindQueue = []; return; }
  remindQueue = remindQueue.filter((e) => needsReminder(e.k));
  if (!remindQueue.length || Date.now() - lastRemind < REMIND_GAP) return;
  const batch = remindQueue.splice(0, REMIND_MAX_NAMES);
  batch.forEach((e) => reminded.add(e.k));
  lastRemind = Date.now();
  const tags = batch.map((e) => '@' + e.n).join(' ');
  say(`${tags} type ${watchCmd()} once so your watchtime can be checked.`);
}

function pick(seed) {
  if (rolling || !['open', 'closed', 'winner'].includes(ga.status)) return;
  const pool = ga.entries.filter((e) => isEligible(e.k) && !ga.winners.includes(e.k));

  if (!pool.length) {
    ga.status = 'closed';
    if (!ga.entries.length) ga.note = 'Nobody entered.';
    else if (ga.winners.length) ga.note = 'Nobody eligible is left to pick.';
    else if (ownOnly()) ga.note = `Nobody who entered has ${minHours()}h of watchtime yet.`;
    else ga.note = `Nobody who entered has ${minHours()}h of watchtime confirmed.`;
    save(GA_KEY, true);
    render();
    return;
  }

  const w = pool[seed % pool.length];
  ga.winners.push(w.k);
  ga.winner = { k: w.k, n: w.n, hours: fmtHours(w.k) };
  ga.status = 'winner';
  ga.note = '';
  save(GA_KEY, true);

  const token = ++rollToken;
  playRoll(pool, w, () => {
    // The giveaway was ended or changed during the draw: show what's current, announce nothing.
    if (token !== rollToken || ga.status !== 'winner' || !ga.winner || ga.winner.k !== w.k) {
      render();
      return;
    }
    render();
    flashCard();
    if (S().announce_winner) {
      const hrs = minHours() > 0 ? ` (${ga.winner.hours}h watched)` : '';
      say(`Congrats @${w.n}, you won the giveaway${hrs}!`);
    }
  });
}

function end() {
  rollToken++;
  remindQueue = [];
  ga = blankGiveaway();
  save(GA_KEY, true);
  save(WATCH_KEY, true);
  render();
}

// ---------- chat ----------

function handleCommand(text, msgId) {
  const [cmd, ...rest] = text.split(' ');
  switch (cmd) {
    case '!gstart':
      start(rest.join(' '));
      return true;
    case '!gclose':
      close();
      return true;
    case '!gpick':
    case '!greroll':
      pick(seedFrom(msgId || Date.now()));
      return true;
    case '!gend':
      end();
      return true;
    default:
      return false;
  }
}

function replyHours(k, name) {
  if (!S().hours_reply || !ownOnly()) return;
  const now = Date.now();
  if (now - (hoursAsked.get(k) || 0) < HOURS_USER_COOLDOWN) return;
  if (now - lastHoursReply < HOURS_GLOBAL_GAP) return;
  hoursAsked.set(k, now);
  lastHoursReply = now;
  const need = minHours();
  let msg = `@${name} you have ${fmtHours(k)}h of watchtime`;
  if (need <= 0) msg += '.';
  else if (isEligible(k)) msg += ', you can win giveaways.';
  else msg += `. You need ${need}h to win giveaways.`;
  say(msg);
}

kb.on('chat', (m) => {
  const user = (m && m.user) || {};
  const k = norm(user.username);
  if (!k) return;

  if (k in WATCH_BOTS) {
    readBotAnswer(k, m);
    return;
  }

  const badges = user.badges || [];
  const text = norm(m.text);
  const isBroadcaster = badges.includes('broadcaster');
  const canControl = isBroadcaster || (S().mods_control && badges.includes('moderator'));
  const isBlocked = blocked().has(k);

  if (!isBroadcaster && !isBlocked) lastSeen.set(k, Date.now());

  if (canControl && text.startsWith('!g') && handleCommand(text, m.id)) return;

  if (text === watchCmd() || text.startsWith(watchCmd() + ' ')) {
    pendingChecks.push({ name: k, at: Date.now(), answered: {} });
    if (pendingChecks.length > 50) pendingChecks.shift();
  }

  const hoursCmd = norm(S().hours_cmd);
  if (hoursCmd && text === hoursCmd && !isBlocked) replyHours(k, user.username);

  if (ga.status === 'open' && !isBroadcaster && matchesKeyword(text)) enter(k, user.username);
});

// ---------- controls and settings ----------

kb.on('control', ({ id, seed }) => {
  if (id === 'start') start();
  else if (id === 'close') close();
  else if (id === 'pick') pick(Number(seed) >>> 0);
  else if (id === 'hide') end();
  else if (id === 'reset_watch') {
    watch = {};
    botWatch = {};
    kb.store.set(WATCH_KEY, {}).catch((e) => console.warn('Reset failed:', e && e.code));
    kb.store.set(BOT_KEY, {}).catch((e) => console.warn('Reset failed:', e && e.code));
    render();
  }
});

kb.on('settings', () => render());

// ---------- this widget's own count ----------

// Runs once a minute. Everyone who chatted in the last few minutes gets one more minute.
function watchTick() {
  if (!kb.stream.live && kb.env !== 'preview') return;
  const windowMs = (Number(S().active_window) || 15) * 60000;
  const now = Date.now();
  let changed = false;
  for (const [k, t] of lastSeen) {
    if (now - t <= windowMs) {
      watch[k] = (Number(watch[k]) || 0) + 1;
      changed = true;
    } else {
      lastSeen.delete(k);
    }
  }
  if (!changed) return;
  watchTicks += 1;
  if (watchTicks % 2 === 0) save(WATCH_KEY);
  if (ga.status === 'open') render();
}

// ---------- drawing ----------

function applyLook() {
  const s = S();
  const st = document.documentElement.style;
  st.setProperty('--accent', s.accent || '#39DB8F');
  st.setProperty('--text', s.text_color || '#FFFFFF');
  st.setProperty('--panel', hexToRgba(s.panel_color || '#002B21', (s.panel_opacity ?? 100) / 100));
  st.setProperty('--font', s.font ? `'${s.font}', system-ui, sans-serif` : 'system-ui, sans-serif');
  $('title').textContent = s.title || 'Giveaway';
}

// The layout is drawn at 400 × 160 and scaled to fill the browser source, so any size
// with the same shape (800 × 320, 600 × 240 ...) stays sharp.
const BASE_W = 400;
const BASE_H = 160;
function fit() {
  const scale = Math.min(window.innerWidth / BASE_W, window.innerHeight / BASE_H) || 1;
  $('root').style.transform = `scale(${scale})`;
}
window.addEventListener('resize', fit);

function showView(name) {
  for (const v of VIEWS) $('v-' + v).hidden = v !== name;
}

function setState(st, label) {
  const root = $('root');
  root.classList.remove('st-idle', 'st-open', 'st-closed', 'st-roll', 'st-win');
  root.classList.add('st-' + st);
  $('state-text').textContent = label;
}

function drawNames() {
  const list = $('names');
  list.replaceChildren();
  const need = minHours();
  for (const e of ga.entries.slice(-6).reverse()) {
    const ok = isEligible(e.k);
    const li = document.createElement('li');
    if (!ok) li.classList.add('no');
    if (e.k === newestEntry) li.classList.add('new');
    const name = document.createElement('span');
    name.textContent = e.n;
    li.append(name);
    if (!ok) {
      const hrs = document.createElement('small');
      hrs.textContent = known(e.k) ? `${fmtHours(e.k)}/${need}h` : `?/${need}h`;
      li.append(hrs);
    }
    list.append(li);
  }
  newestEntry = null;
}

function drawTimer() {
  const el = $('timer');
  if (ga.status !== 'open' || !ga.endsAt) {
    el.hidden = true;
    return;
  }
  const left = Math.max(0, ga.endsAt - Date.now());
  const m = Math.floor(left / 60000);
  const s = Math.floor((left % 60000) / 1000);
  el.textContent = `${m}:${String(s).padStart(2, '0')}`;
  el.classList.toggle('low', left < 10000);
  el.hidden = false;
}

function render() {
  applyLook();
  const root = $('root');
  drawTimer();

  if (ga.status === 'idle') {
    if (kb.env === 'preview') {
      root.classList.remove('hidden');
      setState('idle', 'Idle');
      showView('idle');
    } else {
      root.classList.add('hidden');
    }
    return;
  }

  root.classList.remove('hidden');
  if (rolling) return; // the draw animation owns the card until it lands

  const total = ga.entries.length;
  const eligible = eligibleCount();
  const need = minHours();

  if (ga.status === 'open') {
    setState('open', 'Open');
    showView('open');
    $('kw').textContent = ga.keyword;
    $('n-entries').textContent = total;
    $('n-eligible').textContent = eligible;
    $('elig-wrap').hidden = need <= 0;
    $('req-text').textContent =
      need <= 0 ? 'Anyone can win' : `${need}h+ watchtime to win`;
    drawNames();
  } else if (ga.status === 'closed') {
    setState('closed', ga.note ? 'No winner' : 'Closed');
    showView('closed');
    $('closed-big').textContent = ga.note ? 'No winner' : 'Entries closed';
    $('closed-sub').textContent =
      ga.note || (need > 0 ? `${total} entered, ${eligible} eligible. Drawing soon.` : `${total} entered. Drawing soon.`);
  } else if (ga.status === 'winner' && ga.winner) {
    setState('win', 'Winner');
    showView('win');
    $('win-name').textContent = ga.winner.n;
    const parts = [];
    if (need > 0) parts.push(`${ga.winner.hours}h watched`);
    parts.push(`picked from ${eligible} eligible ${eligible === 1 ? 'entry' : 'entries'}`);
    $('win-sub').textContent = parts.join(' · ');
  }
}

function playRoll(pool, winner, done) {
  rolling = true;
  $('root').classList.remove('hidden');
  setState('roll', 'Drawing');
  showView('roll');
  $('roll-hint').textContent = `Drawing from ${pool.length} eligible ${pool.length === 1 ? 'entry' : 'entries'}`;
  const el = $('roll');
  const steps = pool.length > 1 ? 26 : 1;
  let i = 0;
  const next = () => {
    if (i >= steps) {
      el.textContent = winner.n;
      rolling = false;
      done();
      return;
    }
    el.textContent = pool[Math.floor(Math.random() * pool.length)].n;
    el.classList.remove('tick');
    void el.offsetWidth; // restart the tick animation
    el.classList.add('tick');
    i += 1;
    setTimeout(next, 55 + Math.pow(i / steps, 3) * 380);
  };
  next();
}

function flashCard() {
  const card = $('card');
  card.classList.remove('flash');
  void card.offsetWidth;
  card.classList.add('flash');
}

// ---------- start-up ----------

const isPlainObject = (v) => v && typeof v === 'object' && !Array.isArray(v);

async function init() {
  const savedWatch = await kb.store.get(WATCH_KEY);
  watch = isPlainObject(savedWatch) ? savedWatch : {};
  const savedBot = await kb.store.get(BOT_KEY);
  botWatch = isPlainObject(savedBot) ? savedBot : {};
  const saved = await kb.store.get(GA_KEY);
  if (saved && saved.status) {
    ga = Object.assign(blankGiveaway(), saved);
    if (!Array.isArray(ga.entries)) ga.entries = [];
    if (!Array.isArray(ga.winners)) ga.winners = [];
  }

  // Viewers who chatted just before a reload still count as watching.
  for (const m of kb.chatHistory || []) {
    const k = norm(m.user && m.user.username);
    const t = Date.parse(m.at);
    const badges = (m.user && m.user.badges) || [];
    if (k && t && !(k in WATCH_BOTS) && !badges.includes('broadcaster') && !blocked().has(k)) {
      lastSeen.set(k, Math.max(lastSeen.get(k) || 0, t));
    }
  }

  fit();
  render();
  setInterval(watchTick, 60000);
  setInterval(() => {
    if (ga.status === 'open' && ga.endsAt && Date.now() >= ga.endsAt) close();
    else drawTimer();
    sendReminders();
  }, 1000);
  window.addEventListener('pagehide', flush);
}

init();
