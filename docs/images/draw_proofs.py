# Generates the drawings of docs/PROOFS.md. Run from the repository root: python docs/images/draw_proofs.py
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from svgkit import S  # noqa: E402

RED, GREEN, GREY = '#a33a1f', '#1f7a3f', '#3a3e47'


def lanes(s, top, names, x0=150, x1=905):
    ys = []
    for i, n in enumerate(names):
        y = top + 40 * i
        s.text(30, y + 5, n, 13, GREY, 'start', bold=True)
        s.line([(x0, y), (x1, y)], '#c4c7ce', dash=True)
        ys.append(y)
    return ys


def race(name, title, desc, who, read, sign, commit, bad, entry, refused, fixname):
    s = S(940, 430, title, desc)
    # Panel 1: before
    s.text(30, 30, 'Before: the node agent checks, then acts later', 15, RED, 'start', bold=True)
    o, l, n = lanes(s, 70, [who, 'Log', 'Node agent'])
    s.box(165, n - 16, 190, 32, 'plain', read, size=13)
    s.box(395, o - 16, 150, 32, 'plain', sign, size=13)
    s.arrow([(470, o + 16), (470, l - 16)])
    s.box(395, l - 16, 150, 32, 'data', commit, size=13)
    s.arrow([(355, n), (580, n)], GREY)
    s.box(585, n - 16, 170, 32, 'bad', bad, size=13)
    s.text(905, n + 42, 'it acts on what it read before the commit', 13, RED, 'end', italic=True)
    s.line([(30, 212), (910, 212)], '#d9dbe0')
    # Panel 2: now
    s.text(30, 245, 'Now (' + fixname + '): the act is itself a conditional log entry', 15, GREEN, 'start', bold=True)
    o, l, n = lanes(s, 285, [who, 'Log', 'Node agent'])
    s.box(165, n - 16, 190, 32, 'plain', read, size=13)
    s.box(395, o - 16, 150, 32, 'plain', sign, size=13)
    s.arrow([(470, o + 16), (470, l - 16)])
    s.box(395, l - 16, 150, 32, 'data', commit, size=13)
    s.box(585, n - 16, 170, 32, 'plain', 'asks: ' + entry, size=13)
    s.arrow([(670, n - 16), (670, l + 16)])
    s.box(585, l - 16, 300, 32, 'proven', refused, size=13)
    s.text(905, n + 42, 'the log checks again at the moment of the act', 13, GREEN, 'end', italic=True)
    s.save(name)


race('race-start', 'Race: a pod starts after its deletion was committed',
     'Before: the node agent reads the log (pod wanted), the owner deletes the pod, the deletion is committed, the node '
     'agent starts the pod anyway. Now: the start is a log entry Started(p, n), which the log refuses because the pod is no '
     'longer wanted.',
     'Owner', 'reads the log: pod wanted', 'signs: delete pod', 'delete committed', 'starts the pod',
     'Started(p, n)', 'Started(p, n) refused: not wanted', 'decision D9')

race('race-connect', "Race: a pod is connected after the approval was withdrawn",
     "Before: the node agent reads the log (approval live), B withdraws the approval, the withdrawal is committed, the node "
     "agent connects the pod to B's network anyway. Now: the connect is a log entry Connected(p, r, n), which the log "
     "refuses.",
     'Owner B', 'reads the log: approved', 'withdraws approval', 'withdrawal committed', "connects to B's network",
     'Connected(p, r, n)', 'Connected(p, r, n) refused: not joined', 'decision D9')

# Exec requests and restarts
s = S(940, 330, 'Exec requests name one run of a pod',
      'If a restart kept the instance ID, an exec request the owner signed for the first run would reach the restarted '
      'pod, which the owner never saw. With a new instance ID per start, the request names the old run and is not '
      'delivered.')
s.text(30, 30, 'If a restart kept the instance ID (attack found)', 15, RED, 'start', bold=True)
s.box(30, 50, 260, 56, 'data', 'pod p, run 1', ['owner signs: exec on p'])
s.box(330, 50, 160, 56, 'untrusted', 'node VM kills p', [])
s.box(530, 50, 170, 56, 'data', 'restart: still "p"', ['run 2'])
s.box(740, 50, 170, 56, 'bad', 'exec delivered', ['to run 2'])
for a, b in [(290, 328), (490, 528), (700, 738)]:
    s.arrow([(a, 78), (b, 78)])
s.text(30, 135, 'The owner asked for a session in the pod they saw; it opens in another one.', 13, RED, 'start', italic=True)
s.line([(30, 160), (910, 160)], '#d9dbe0')
s.text(30, 192, 'The rule (SPEC 5.3): every start uses a new instance ID (proven)', 15, GREEN, 'start', bold=True)
s.box(30, 212, 260, 56, 'data', 'pod p, run 1', ['owner signs: exec on p'])
s.box(330, 212, 160, 56, 'untrusted', 'node VM kills p', [])
s.box(530, 212, 170, 56, 'data', "restart: new ID p'", [])
s.box(740, 212, 170, 56, 'proven', 'exec not delivered', ["it names p, not p'"])
for a, b in [(290, 328), (490, 528), (700, 738)]:
    s.arrow([(a, 240), (b, 240)])
s.text(30, 300, 'Also proven: each request is delivered at most once, and only after it is committed in the log.', 13, GREEN, 'start', italic=True)
s.save('exec-runs')

# Page leak, shown as a pair of runs
s = S(940, 360, 'A page leak, found as a difference between two runs',
      'Run 1 does all commands, run 2 skips the other pod B. B writes 1 into its page and unmaps it. A maps a page and gets '
      'the same physical page. Without wipe, A reads 1 in run 1 but 0 in run 2: A can tell what B did. With wipe, both '
      'runs show 0.')
steps = ['B writes 1', 'B unmaps', 'A maps a page', 'A reads it']
xs = [170, 360, 550, 740]
for x, t in zip(xs, steps):
    s.text(x + 75, 36, t, 14, GREY, bold=True)
for row, (label, y, vals, note) in enumerate([
        ('Run 1: all commands', 60, ['1', '1 (free)', '1 (A)', 'A sees 1'], None),
        ('Run 2: only A', 150, ['0', '0 (free)', '0 (A)', 'A sees 0'], None)]):
    s.text(30, y + 32, label.split(':')[0] + ':', 13, GREY, 'start', bold=True)
    s.text(30, y + 50, label.split(': ')[1], 12, GREY, 'start')
    for i, (x, v) in enumerate(zip(xs, vals)):
        skipped = row == 1 and i < 2
        kind = 'untrusted' if skipped else ('bad' if i == 3 else 'data')
        s.box(x, y, 150, 64, kind, 'page 0' if i < 3 else '', [v if not skipped else 'skipped'] if i < 3 else [v])
        if i < 3:
            s.arrow([(x + 150, y + 32), (x + 188, y + 32)])
s.text(470, 250, 'Without wipe: A sees a difference between the runs, so B leaks to A (attack found in 4 steps).', 14, RED, bold=True)
s.text(470, 280, 'With wipe on map (and scrub on unmap), both runs show 0 in every reachable pair: proven,', 14, GREEN, bold=True)
s.text(470, 302, 'for page contents of any size, with 61,783 value patterns checked by the Isabelle checker.', 14, GREEN)
s.text(470, 335, '"Separation" means exactly this: nothing A can see depends on what B did.', 13, GREY, italic=True)
s.save('page-leak')

# How the checker catches a missing state
s = S(940, 300, 'The checker catches a missing state',
      'The sweep found s0, s1 and s3 but missed s2. The checker applies every command to every listed state itself, computes '
      's2 from s0, does not find it in the list, and rejects.')
s.circle(110, 150, 30, 'data', 's0', 15)
s.circle(300, 80, 30, 'data', 's1', 15)
s.circle(300, 220, 30, 'bad', 's2', 15)
s.circle(490, 80, 30, 'data', 's3', 15)
s.arrow([(138, 138), (272, 92)], label='a', lx=200, ly=100)
s.arrow([(138, 162), (272, 208)], color=RED, label='b', lx=200, ly=212)
s.arrow([(330, 80), (458, 80)], label='c', lx=394, ly=70)
s.text(300, 272, 'missed by the sweep', 13, RED, italic=True)
s.box(580, 40, 330, 70, 'untrusted', 'Certificate from the sweep', ['{ s0, s1, s3 }'])
s.box(580, 130, 330, 130, 'proven', 'Checker (proven in Isabelle)',
      ['start state listed?  yes', 'every successor listed?', 'step(s0, b) = s2: not listed', '=> REJECTED'])
s.save('checker-gap')

# Device interrupt
s = S(940, 300, 'Device interrupts must wait for their VM',
      "Pod B sends I/O through the driver VM D. If the device's interrupt is taken during A's turn, A notices that the kernel "
      "ran, so B has signalled A through D. Holding the interrupt until D's next turn closes this channel.")
turns = ['A', 'B', 'D', 'A', 'D']
for i, t in enumerate(turns):
    s.box(70 + 160 * i, 120, 150, 50, 'plain', t)
s.text(30, 150, 'turns', 13, GREY, 'start', bold=True)
s.arrow([(70, 195), (880, 195)], GREY)
s.text(880, 215, 'time', 12, GREY, 'end')
s.arrow([(305, 118), (360, 80), (395, 118)], label='B sends I/O through D', lx=350, ly=68)
s.arrow([(590, 40), (590, 117)], color=RED)
s.text(590, 32, 'device interrupt for D', 13, RED, bold=True)
s.text(560, 230, "without the rule: A's turn is interrupted,", 13, RED, 'end')
s.text(560, 248, 'A notices: B -> D -> A is a channel (attack found)', 13, RED, 'end')
s.arrow([(600, 100), (700, 85), (765, 117)], color=GREEN, dash=True)
s.text(720, 230, "with the rule: held until D's turn", 13, GREEN, 'start')
s.text(720, 248, 'separation proven', 13, GREEN, 'start')
s.save('irq-device')
print('drawings written')
