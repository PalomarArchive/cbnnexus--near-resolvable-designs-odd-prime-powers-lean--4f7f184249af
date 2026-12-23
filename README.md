# Near-resolvable designs for every odd prime power

For any odd prime power **q**, there is a schedule for **q² + 1** players in
which each player rests once. Every round splits the other players into
q groups of q. Each pair plays together exactly q − 1 times, and no group
ever repeats. In design terminology this is a simple near-resolvable
2-(q² + 1, q, q − 1) design.

For example, 290 players can play 290 rounds in 4,930 distinct groups of
17. Each of the 41,905 pairs meets 16 times.

## What Lean proves

[Challenge.lean](Challenge.lean) states the problem independently.
`NRB.odd_prime_power` proves the general statement.
`NRB.players290` specializes it to q = 17.
Both proofs are in [Solution.lean](Solution.lean), with supporting files in
[NRB](NRB/). This repository contains the substantive proof.

In `NRB.ExistsDesign`, players index rounds by the player resting, and a
second finite type indexes the groups within a round. A finite set gives
the membership of each group. The definition requires injectivity across
all positions, the size of every group, the absence of the resting player,
a unique position for every other player, and the exact number of positions
containing any two distinct players. These conditions impose no symmetry.

[R. Julian R. Abel (2017), pp. 25–26](https://ajc.maths.uq.edu.au/pdf/67/ajc_v67_p025.pdf)
defines near resolvability and reports a flaw in earlier proofs for odd
prime powers. Abel lists both 82 and 290 as unknown at that time. We give
an independent construction and require all blocks to be distinct.
We make no claim of priority. We do not address other orders, uniqueness,
or stronger bounds on intersections between blocks. The proof is
noncomputable and establishes existence without certifying a particular
file of schedules.

## How the proof works

1. **Players.** [Tower](NRB/Tower.lean) uses quadratic extensions
   F ⊂ K ⊂ L with |F| = q. Write K = F(i) and L = K(w), where i² and D = w²
   are nonsquares in the corresponding smaller fields. Write π for the
   coefficient of i. For x = a + bw in L put N(x) = a² − Db² and
   Q(x) = π(N(x)). Use the symmetric F-bilinear form
   B(a + bw, e + fw) = π(ae − Dbf). The player representatives are 1 and
   π(Db²)/2 + i + bw for b in K. They are isotropic. Orthogonal isotropic
   vectors with the first nonzero are proportional over F, by a determinant
   identity and the fact that every element of F is a square in K.
2. **Rounds.** [Normals](NRB/Normals.lean) chooses r in K with
   r² = N(x) for each player x. In the round resting x, position t in F
   takes all other players orthogonal to z = (w + tr)x/r. Distinct players
   are never orthogonal, so each active player has one position. All these
   normals have Q(z) = −π(D) ≠ 0. Since N(z) + D = (tr)², a normal up to
   sign and one bit recover the position. The bit distinguishes the two
   signs of tr, or, at zero, whether r is real or purely imaginary.
3. **Bounds.** [Geometry](NRB/Geometry.lean) uses three independent
   pairings to bound the size of an affine slice by q. Projection into
   such a slice bounds each block by q. Three common players force two
   normals to be proportional, which ensures simplicity once the block
   size is known. For a fixed pair of players there are at most q + 1
   vectors of the prescribed level perpendicular to both, by stereographic
   projection. Counting both signs and using the bit above bounds the
   number of joint occurrences by q + 1 before the byes are deleted.
   Deleting the two byes leaves at most q − 1 meetings.
4. **Equality.** [Counting](NRB/Counting.lean) counts all active players
   in each round. The upper bounds on block sizes sum to exactly that
   total. Next, for each player, the upper bounds on meetings with all
   partners sum to the exact number of meetings. Thus every bound is
   attained. Mathlib's Galois fields supply F for each odd prime power.

## Checking the proof

Use Lean 4.37.1 and the Mathlib revision in the manifest. To fetch just
the required cache and build, run

```sh
lake exe cache get Mathlib.FieldTheory.Finite.GaloisField Mathlib.Algebra.QuadraticAlgebra.Basic Mathlib.Algebra.IsPrimePow Mathlib.Tactic.LinearCombination Mathlib.Tactic.Linarith Mathlib.Tactic.Module
lake build
```

The two intentional holes in Challenge are the statements to be compared.
The solution contains no holes. To inspect the dependencies, run

```sh
printf 'import Solution\n#print axioms NRB.odd_prime_power\n#print axioms NRB.players290\n' | lake env lean --stdin
```

On Linux with bubblewrap and user namespaces available, run
`lake comparator` in a fresh clone. The permitted axioms are
`propext`, `Classical.choice` and `Quot.sound`.

## Authorship and review

Christopher Nelson (Multitude Observatory - Multipass AI LLC,
[ORCID](https://orcid.org/0009-0008-1359-2574)) is the responsible author
and maintainer. Multitude ran the research autonomously. GPT-6.3 Astra
found the construction and wrote the Lean development and documentation.
Gemini 4 Neon independently checked the mathematical argument and tested
finite examples before formalization. Claude Fable 5.2, which wrote none
of the Lean code, audited the package on 23 December 2026. It compared
`NRB.ExistsDesign` and both theorems with the definition of near
resolvability and the open cases in Abel's paper, searched the Lean
sources for ways around the kernel, and rebuilt the proof from a fresh
clone on another machine. There the build, Lean's kernel checker and
Lean's comparator accepted it, and six deliberately damaged copies were
refused, two by the build and four by the comparator. It changed only
this section and the review entries of the metadata. No person has
reviewed the proof.
See [formalization.yaml](formalization.yaml) for the model identifiers
and review status.
