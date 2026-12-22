# Generates the drawings in docs/images. Run from the repository root: python docs/images/draw.py
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from svgkit import S, K  # noqa: E402


# 1. Overview: who is trusted
s = S(940, 560, 'qedsweeper: overview',
      'In Isabelle: the model, a specification reviewed by people, then the edge and symmetry theorems and the soundness theorem; the code generator produces '
      'the checker. Search path: the untrusted search on GPU or CPU, with a copy of the model and the reductions, '
      'produces a certificate, a list of states. Check path: the proven checker, with the proven reductions, accepts '
      'or rejects it. A bad state found is replayed with real values; if it does not replay, the classes are split.')
s.text(30, 34, 'Isabelle/HOL (written once, for values of any size)', 14, '#0f3d20', 'start', bold=True)
s.box(30, 48, 168, 86, 'trusted', 'Model', ['step function and', 'property: reviewed'])
s.box(214, 48, 160, 86, 'proven', 'Edge theorems', ['one per command:', 'classes are exact'])
s.box(390, 48, 160, 86, 'proven', 'Symmetry theorem', ['renaming pods and', 'slots changes nothing'])
s.box(566, 48, 160, 86, 'proven', 'Soundness theorem', ['accepted list =>', 'property holds'])
s.box(742, 48, 168, 86, 'trusted', 'Code generator', ['Isabelle -> Standard ML,', 'compiled by Poly/ML'])
s.arrow([(198, 91), (212, 91)])
s.arrow([(374, 91), (388, 91)])
s.arrow([(550, 91), (564, 91)])
s.arrow([(726, 91), (740, 91)])
s.text(100, 196, 'Search path (untrusted: an error can only make the checker reject)', 14, '#2f323a', 'start', bold=True)
s.text(860, 196, 'Check path (proven)', 14, '#0f3d20', 'end', bold=True)
s.box(30, 210, 300, 120, 'untrusted', 'Search (GPU or CPU)', ['the model, written again in Rust and CUDA;',
      'every reachable state, level by level;', 'reductions: classes, patterns, symmetry'])
s.box(370, 210, 170, 120, 'data', 'Certificate', ['list of reduced states', '(or pairs of runs)'])
s.box(580, 210, 330, 120, 'proven', 'Checker', ['generated from Isabelle, uses the', 'proven reductions: start in list,',
      'closed under steps, no bad state'])
s.arrow([(70, 134), (70, 208)], label='same model', lx=116, ly=170)
s.arrow([(884, 134), (884, 208)])
s.arrow([(330, 270), (368, 270)])
s.arrow([(540, 270), (578, 270)])
s.box(720, 390, 190, 62, 'proven', 'Proven', ['for every value'])
s.arrow([(815, 330), (815, 388)], label='accepts', lx=862, ly=364)
s.box(300, 390, 190, 62, 'bad', 'Refuted', ['real attack, replayed'])
s.box(510, 390, 190, 62, 'untrusted', 'Undecided', ['classes too coarse'])
s.arrow([(155, 330), (155, 421), (298, 421)], label='bad state found', lx=205, ly=410)
s.arrow([(605, 390), (605, 360), (250, 360), (250, 332)], dash=True, label='split the classes, search again', lx=430, ly=354)
s.text(155, 440, 'replays with real values: Refuted', 12, '#3a3e47', 'middle', italic=True)
s.text(155, 456, 'does not replay: Undecided', 12, '#3a3e47', 'middle', italic=True)
s.legend(500, [('proven', 'proven in Isabelle', 170), ('trusted', 'trusted, not proven', 170),
               ('untrusted', 'untrusted', 110), ('data', 'data', 80), ('bad', 'attack found', 120)])
s.text(30, 544, 'Trusted base: the model, reviewed by people; the Isabelle kernel, its code generator and Poly/ML; about 20 lines of glue.',
       12, '#5b606b', 'start')
s.save('overview')

# 2. Two graphs
s = S(940, 470, 'The real graph and the class graph',
      'Above: the real state graph, very large or infinite. Below: the class graph, small and finite. Each real state belongs '
      'to one class; each real step is matched by a step between classes, proven once per command.')
s.text(30, 34, 'Real graph: one node per state, values of any size (infinite)', 14, '#22252b', 'start', bold=True)
import random
random.seed(4)
groups = [(110, 'K0'), (330, 'K1'), (550, 'K2'), (770, 'K3')]
pts = {}
for gx, name in groups:
    for i in range(7):
        x = gx + random.randint(-70, 70)
        y = 70 + random.randint(0, 110)
        pts.setdefault(name, []).append((x, y))
for (a, _), (b, _) in zip(groups, groups[1:]):
    pass
edges = [('K0', 'K1'), ('K1', 'K2'), ('K2', 'K3'), ('K1', 'K1'), ('K2', 'K1'), ('K3', 'K2')]
for a, b in edges:
    for i in range(4):
        p, q = random.choice(pts[a]), random.choice(pts[b])
        if p != q:
            s.line([p, q])
for gx, name in groups:
    s.o.append(f'<ellipse cx="{gx}" cy="125" rx="92" ry="72" fill="none" stroke="#1f7a3f" stroke-width="1.4" stroke-dasharray="5 4"/>')
    s.text(gx + 70, 66, name, 13, '#1f7a3f', bold=True)
colors = {'K0': 'data', 'K1': 'data', 'K2': 'data', 'K3': 'data'}
for name, ps in pts.items():
    for x, y in ps:
        s.circle(x, y, 6, colors[name])
s.text(880, 125, '...', 22, '#5b606b')
s.text(30, 250, 'Class graph: one node per class (small, finite)', 14, '#0f3d20', 'start', bold=True)
for gx, name in groups:
    s.circle(gx, 330, 30, 'proven', name, 15)
    s.line([(gx, 197), (gx, 296)], '#1f7a3f', dash=True)
for (a, _), (b, _) in zip(groups, groups[1:]):
    s.arrow([(a + 32, 322), (b - 32, 322)])
    s.arrow([(b - 32, 340), (a + 32, 340)])
s.o.append('<path d="M 315 302 C 300 262, 360 262, 345 302" fill="none" stroke="#3a3e47" stroke-width="2" marker-end="url(#a)"/>')
s.text(470, 395, 'Edge theorem, once per command c: every real state in class K steps with c into the classes the edge names.', 13, '#0f3d20')
s.text(470, 418, 'A branch of the sweep ends at a node already found, so the sweep always ends.', 13, '#0f3d20')
s.text(470, 448, 'Dashed outlines: the real states that form one class.', 12, '#5b606b')
s.save('two-graphs')

# 3. GPU sweep
s = S(940, 430, 'One level of the GPU sweep',
      'The frontier of new states is processed by one kernel per command. Each thread takes one state, applies the command, '
      'and tries to mark the result as seen. Only the first thread to mark a state appends it to the next frontier.')
s.box(30, 40, 170, 300, 'data', 'Frontier', ['states found in', 'the last level', '', 's1  s2  s3 ...', '', '(one thread', 'per state)'])
for i, c in enumerate(['Map', 'Unmap', 'Write v', '...']):
    y = 50 + i * 72
    s.box(260, y, 170, 56, 'untrusted', f'kernel: {c}', ['same command,', 'all states at once'], 14)
    s.arrow([(200, 190), (258, y + 28)])
    s.arrow([(430, y + 28), (488, 190)])
s.box(490, 110, 200, 160, 'untrusted', 'Seen set', ['bit array (states up to', '32 bits) or hash table', '(pairs, 64 bits),', 'marked with one', 'atomic operation'])
s.box(740, 40, 170, 130, 'data', 'Next frontier', ['only states marked', 'first by this thread'])
s.box(740, 210, 170, 130, 'bad', 'Already seen', ['the branch ends here:', 'same state, same', 'standard form or class'])
s.arrow([(690, 160), (738, 105)], label='new', lx=705, ly=120)
s.arrow([(690, 220), (738, 275)], label='seen', lx=705, ly=262)
s.text(470, 372, 'Each level runs until no new state appears (Proven), a state breaks the property (bad state found),', 13, '#22252b')
s.text(470, 392, 'or the capacity is reached (Undecided). The CPU runs the same algorithm on threads, as a cross-check.', 13, '#22252b')
s.save('gpu-sweep')

# 4. Pairs for separation
s = S(940, 420, 'Separation as a check on pairs of runs',
      'Two runs start equal. Commands of the observing pod run in both, commands of other pods only in run 1. Separation '
      'holds if the observing pod sees the same in both runs in every reachable pair. Pairs are stored by their pattern of equal values.')
s.box(30, 40, 160, 70, 'plain', 'Start', ['both runs equal'])
s.box(250, 20, 300, 56, 'data', 'Run 1', ['commands of all pods'])
s.box(250, 92, 300, 56, 'data', 'Run 2', ['commands of the observing pod only'])
s.arrow([(190, 62), (248, 48)])
s.arrow([(190, 88), (248, 120)])
s.box(610, 40, 300, 90, 'proven', 'Same view?', ['what the observing pod sees:', 'its slots and their contents'])
s.arrow([(550, 48), (608, 70)])
s.arrow([(550, 120), (608, 100)])
s.text(30, 200, 'Stored by the pattern of equal values (values renamed by first appearance, 0 kept):', 14, '#22252b', 'start', bold=True)
s.box(30, 220, 410, 90, 'plain', 'Real pair', ['run 1 data: [ 0, 917, 42, 917 ]', 'run 2 data: [ 0, 42, 0, 5 ]'])
s.box(500, 220, 410, 90, 'proven', 'Pattern', ['run 1 data: [ 0, 1, 2, 1 ]', 'run 2 data: [ 0, 2, 0, 3 ]'])
s.arrow([(440, 265), (498, 265)])
s.text(470, 345, 'A write is "a value already present" or "a new value": a few commands stand for every possible value.', 13, '#22252b')
s.text(470, 367, 'Proven: renaming values commutes with every step, and does not change whether the views are equal.', 13, '#0f3d20')
s.text(470, 397, 'With symmetry, one observing pod covers all pods; without it, each pod observes in turn.', 12, '#5b606b')
s.save('pairs')

# 5. Layers
s = S(940, 330, 'qedsweeper inside layered proofs',
      'Each layer exports a minimal basis of theorems. qedsweeper takes the classes and what a domain can observe from the '
      'basis of the layer below, sweeps the layer, and its accepted certificate becomes a theorem in the basis for the layer above.')
s.box(30, 30, 880, 60, 'plain', 'Layer above', ['uses only the exported basis'])
s.box(30, 130, 560, 90, 'untrusted', 'qedsweeper on this layer', ['classes and projections from the basis below,', 'sweep, certificate, generated checker'])
s.box(620, 130, 290, 90, 'proven', 'Exported basis', ['theorems from accepted', 'certificates and proofs'])
s.box(30, 260, 880, 50, 'proven', 'Layer below', ['its basis: what each domain can observe, valid value classes'])
s.arrow([(590, 175), (618, 175)])
s.arrow([(765, 130), (765, 92)])
s.arrow([(310, 258), (310, 222)])
s.save('layers')
print('ok')
