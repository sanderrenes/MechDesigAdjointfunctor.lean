# Decisions

Append-only. One entry per decision that a reader of the code could not reconstruct from
the code itself. Newest last. Record the **alternative rejected** and **why** — a decision
without its discarded alternative is just a description.

---

## D1 — Order **Mech**'s morphisms by *surplus*, not by *transfer*
**Date:** 2026-07-13 · **Branch:** `surplus-order` · **Commit:** `d064a7b`

`MechHom` carries `hSurp : ∀ θ ≥ θ_min, V_m θ ≤ V_m' θ` where `V(θ) = v(q θ, θ) − t θ`.
It carries **no** transfer condition.

**Rejected: order by the transfer** (`hTransf : m.t θ ≤ m'.t θ`), which is what the original
formulation used. That field makes `T : Alloc → Mech` **not a functor**: `t*(r) ≤ t*(r')`
does not follow from `r.q ≤ r'.q` for general `v`. It requires *convexity of `v` in the
allocation*, and `mirrleesValue y θ = θ·h(y) − g(y/θ)` is **concave** in `y` in the standard
regime (`h` concave, `g` convex). A transfer order therefore breaks the Mirrlees
instantiation and destroys the unification claim, which is the point of the paper. This was
the source of the long-standing `sorry` on `T.map`.

**Why surplus works:** quasilinearity. The numeraire enters utility linearly, so `t` is
recoverable from `(q, V)` as `t θ = v(q θ) θ − V θ` — no information about transfers is lost.
But `V_{T(r)}(θ) = ∫ D_r` collapses to the bare envelope integral, so `V_{T(r)} ≤ V_{T(r')}`
reduces to a pointwise inequality between integrands, which is exactly **single crossing** —
an assumption both settings already make. See `Tmech_surplus_mono`.

**Also rejected: require convexity of `v` in the allocation.** It would restore the transfer
order and give a genuine adjunction — for Myerson only. Mirrlees fails it. Buying the
categorical story at the cost of the unification is a bad trade.

---

## D2 — Drop `h_spread` from `AllocHom` and `MechHom`
**Date:** 2026-07-13 · **Commit:** `d064a7b`

Spread monotonicity (`Monotone (fun θ => r'.q θ − r.q θ)`) existed *only* to prop up the
transfer-ordered `T.map`. Under D1, `T.map` follows from single crossing alone and never
uses it. Dropping it leaves **Alloc** as the plain pointwise order on monotone allocation
rules, which is what Definition 1.5 always intended.

---

## D3 — The adjunction is `T ⊣ Q`, not `Q ⊣ T`; `T(r)` is **initial**, not terminal
**Date:** 2026-07-13 · **Commit:** `d064a7b`

Under the surplus order, IR (`V(θ_min) ≥ 0`) makes `T(r)` the *minimal-rent* mechanism in
its fiber, so arrows run **out** of it. `T` is the left adjoint; `T` preserves colimits and
`Q` preserves limits. `T_terminal` became `T_initial`.

**Rejected: keep `Q ⊣ T` by normalising `IsIR` to `V(θ_min) = 0`.** That collapses each
fiber to a single object and makes `Mech ≃ Alloc` outright — see D4.

---

## D4 — `IsIR` stays an **inequality** (`V(θ_min) ≥ 0`); the normalisation lives in `Mech₀`
**Date:** 2026-07-13 · **Commit:** `095fccb`

**Rejected: define `IsIR` as `V(θ_min) = 0`.** It would give the cleaner headline
(`Mech ≃ Alloc` directly) but a *weaker theorem*: revenue equivalence would become true by
construction of the objects, migrating the content into the well-definedness of `Mech` rather
than being a claim proved about it.

Keeping the inequality means the fiber over an allocation is a genuine one-parameter family
indexed by boundary rent (`surplus_split`), which is what makes Move 1 substantive and Move 3
a real restriction. The docstring previously *described* the normalisation while the
definition asserted the inequality; corrected in `095fccb`.

---

## D5 — The boundary condition is **equal rent**, not **zero rent**
**Date:** 2026-07-13 · **Commit:** `d064a7b`

`masterTheorem_transferInvariance` requires `V₁(θ_min) = V₂(θ_min)` (`hV₀`), not
`V(θ_min) = 0`. `envelope_transfer_shift` (`m.t θ = t*(θ) − V_m(θ_min)`) makes this exact:
revenue equivalence needs *equal* rent, never *zero* rent.

This matches `mirrlees_unique_from_IC`, which already quantified over a common `V₀`. The
abstract layer had been proving something **narrower than its own instantiation**.

Side effect: transfer invariance uses neither single crossing nor IR — only IC's envelope
condition. SC is needed to build `T`; IR to orient the adjunction; neither for revenue
equivalence itself.

---

## D6 — The paper's arc is three moves
**Date:** 2026-07-13 · **Commit:** `0225ed4`

1. **General:** `T ⊣ Q` on all of **Mech**; `T` fully faithful; `T(r)` initial; fiber
   coordinate is the boundary rent.
2. **Comonad:** `T ∘ Q` strips the rent (`zeroRent_TQ`); the counit is invertible exactly on
   zero-rent objects.
3. **Normalised:** `Alloc ≌ Mech₀` (`equivAllocMech₀`) — adjoint in both directions. The
   Taxation Principle.

The content is in Moves 1 and 2. **Move 3 is cheap, as equivalences always are** — say so in
the paper rather than letting a referee say it.

---

## D7 — The envelope hypothesis is **one-sided**: continuity + a right derivative
**Date:** 2026-07-13 · **Branch:** `surplus-order` · **Phase 0**

`hEnv` now reads

```lean
hVcont : ContinuousOn (fun s => v (r.q s) s - m.mech.t s) (Set.Ioi 0)
hEnv   : ∀ θ > 0, HasDerivWithinAt (fun s => v (r.q s) s - m.mech.t s)
                    (typeDerivAlongAlloc v r θ) (Set.Ioi θ) θ
```

**Rejected: the two-sided `HasDerivAt` we had.** It is not merely stronger than needed — it
is **false** for the canonical optimal auction. A posted price with reserve `p`
(`q θ = 1{p ≤ θ}`) is monotone, IC and IR, and has surplus `V θ = max (θ - p) 0`, which has
slope `0` from the left and `1` from the right at `p`. It has *no* derivative there, for any
candidate value — proved as `PostedPrice.postedPrice_not_hasDerivAt`.

So the old hypothesis was **unsatisfiable** for every auction with a reserve price and every
allocation with a bunching region: `revenueEquivalence` could not be applied to the
mechanisms it most wants to talk about. This was a scope hole, not a stylistic choice.

**Why one-sided works:** the right derivative survives the kink — at `p` it is `1 = q p` —
and mathlib's `integral_eq_sub_of_hasDeriv_right` only ever needed
`ContinuousOn` + `HasDerivWithinAt … (Set.Ioi x) x` on the open interval. The envelope
identity holds; only two-sidedness fails. Discharged for the posted price in
`PostedPrice.postedPrice_hasEnvelope`.

Every previous caller still typechecks: `HasDerivAt.hasDerivWithinAt` makes this a strict
weakening. Cost: one extra hypothesis (`hVcont`) at each site.

---

## D8 — Continuity of the surplus is **derived from IC**, not assumed
**Date:** 2026-07-13 · **Branch:** `surplus-order` · **Phase 1**

`surplus_split` no longer takes a `ContinuousOn` hypothesis. It takes a regularity
hypothesis on the *value function* —

```lean
L : NNReal
hvLip : ∀ θ' : ℝ, LipschitzOnWith L (v (m.mech.q θ')) (Set.Ici θ_min)
```

— and derives continuity of the surplus from `m.hIC` via `surplus_ic_sandwich`:

```
v(q θ₁, θ₂) − v(q θ₁, θ₁)  ≤  V(θ₂) − V(θ₁)  ≤  v(q θ₂, θ₂) − v(q θ₂, θ₁)
```

Both bounds move the *type* while holding the *allocation* fixed, so each is bounded by
`L·|Δθ|`, giving `surplus_lipschitzOn` and hence `surplus_continuousOn`.

**This is what finally makes `hIC` load-bearing.** Verified the only way that can be
trusted here (see `CLAUDE.md`): commenting out `surplus_ic_sandwich` **breaks the build**.
The chain `revenueEquivalence → masterTheorem_transferInvariance → mechIso_… →
surplus_split → surplus_continuousOn → surplus_lipschitzOn → surplus_ic_sandwich → m.hIC`
is real.

**Rejected: keep assuming `ContinuousOn`.** It compiles, but it leaves incentive
compatibility unused — the theorems would remain *about mechanisms that happen to have a
continuous surplus*, not about IC mechanisms.

**Note on the hypothesis shape.** `hvLip` quantifies over the allocations the mechanism
*actually uses* (`v (m.mech.q θ')`), not over all of `A`. A bound uniform over all of `A`
would be **false** for `MyersonAlloc = ℝ` (take `a → ∞`). Discharged for Myerson by
`myerson_lipschitz` (allocation probabilities in `[-1,1]` give `L = 1`), and for the posted
price by `PostedPrice.postedPrice_lipschitz`. The Mirrlees discharge is on paper but not yet
in Lean — see `TODO.md`.

---

## D9 — The envelope family lives on `[θ_min, ∞)`, not `(0, ∞)`
**Date:** 2026-07-13 · **Phase 1**

`surplus_split`, `envelope_transfer_shift` and `envelope_transfer_unique` now conclude for
`θ_min ≤ θ` rather than `0 < θ`.

**Forced by D8.** `IsIC` only constrains reports and types `≥ θ_min`, so the IC sandwich —
and therefore continuity of the surplus — is available only on `[θ_min, ∞)`. Nothing below
`θ_min` is derivable from IC, so claiming it there was never honest. The model has no
economic content below `θ_min` anyway, and every caller already worked on `[θ_min, ∞)`.

---

## D10 — The envelope condition is **derived from IC** (Milgrom–Segal). `hEnv` is gone.
**Date:** 2026-07-13 · **Branch:** `surplus-order` · **Phase 2**

`surplus_hasDerivWithinAt` proves what `hEnv` used to assume: the surplus has a right
derivative equal to the envelope integrand, at every physical type. Divide the IC sandwich
by `y − θ > 0`; the lower bound is a slope of `v(q θ, ·)` and tends to `D θ`; the upper bound
is a slope of `v(q y, ·)`, which the **mean value theorem** turns into `∂_θ v(q y, ξ)` for
`ξ ∈ (θ, y)`; as `y ↓ θ` both collapse to `θ`. Squeeze.

`hEnv` no longer appears anywhere in `MasterTheorem.lean` or `Corollaries.lean`.

**The one surviving hypothesis, and why it is shaped oddly.** `A` carries **no topology** in
this framework, so "`q` is right-continuous" is not even *statable*. Instead:

```lean
hW : ∀ θ, θ_min ≤ θ → ContinuousWithinAt (fun p : ℝ × ℝ => deriv (v (r.q p.1)) p.2)
                        (Set.Ici θ ×ˢ Set.Ici θ) (θ, θ)
```

**Rejected: add `[TopologicalSpace A]` to the framework** and assume right-continuity of `q`
plus joint continuity of `∂_θ v`. That would have touched every declaration in the project,
and it is *stronger* than what the squeeze needs. `hW` asks only for what is actually used:
the composite `(s, u) ↦ ∂_θ v(q s, u)` continuous at the diagonal from the upper-right.

In the Myerson setting `∂_θ v(a, u) = a`, so `hW` **is** precisely right-continuity of `q` —
and the posted price satisfies it (`PostedPrice.postedPrice_hW`): `q` jumps *up* at the
reserve, and `q p = 1`. The reserve-price auction, which the original two-sided `HasDerivAt`
excluded outright, now sails through the derivation.

**Superseded 2026-11-29.** `hW` is no longer a hypothesis of the envelope theorem `surplus_split` or anything
built on it: the proof there goes through almost-everywhere differentiability of the Lipschitz surplus, which
needs no continuity of the allocation. `hW` survives only in `surplus_hasDerivWithinAt` (the pointwise right
derivative), and `no_uniform_hW` / `postedPrice_hW` remain as theorems about it. The text above is the
reasoning that led to `hW` and is kept as history.

---

## D11 — `hMono` stays a field of `ICIRMechanism`
**Date:** 2026-07-13 · **Phase 2**

**Rejected: drop `hMono` and derive it from `hIC` + SC via `IC_implies_monotone`.**
`IC_implies_monotone` concludes `MonotoneOn m.mech.q (Set.Ici θ_min)` — monotone on the
*physical domain only*. The field `hMono : Monotone mech.q` is monotonicity on **all of ℝ**,
which IC cannot give, because `IsIC` says nothing about types below `θ_min`. The two are not
interchangeable, so the field stays.

`IC_implies_monotone` therefore remains without a consumer. It is retained as a documented
consistency check: it shows the `hMono` field is not an *extra* economic assumption on the
domain where the model has content. Recorded rather than silently deleted.

---

## D12 — Drop the hypotheses the corollaries do not use; make the categorical route explicit
**Date:** 2026-07-13 · **Branch:** `surplus-order`

`taxationPrinciple` no longer takes `hg_pos`, `hh_mono`, `hSM` (the Spence–Mirrlees
conditions) or `hintC`; `revenueEquivalence` no longer takes `hintC`.

**Rejected: keep them to document the setting.** They were *unused*, and carrying an unused
hypothesis overstates what a theorem needs — a reader (or referee) reasonably assumes every
hypothesis is load-bearing. Transfer invariance needs **neither single crossing nor IR**: SC
is what makes `T` a functor, IR is what orients the adjunction, and revenue equivalence needs
neither. Dropping them *strengthens* the statements.

Separately, `transferInvariance_via_T` derives Theorem 4.5(iii) for normalised mechanisms by
going `m₁ ≅ T(r) ≅ m₂` and applying `transfer_eq_of_iso`, giving `masterTheorem_isomorphism`
a consumer and demonstrating that the route through `T` is genuinely available.

`adj_T_Q` still has no consumer. **That is correct and should not be "fixed":** an adjunction
is *structure*, not a lemma. Contriving a dependency on it would be dishonest. The module
docstring says so plainly.

---

## D13 — `myersonTransfer` and `transferFormula` differ by the rent below `θ_min`
**Date:** 2026-07-13 · **Branch:** `surplus-order`

`myerson_transferFormula_eq_myersonTransfer`:

```
transferFormula(θ_min)(θ)  =  myersonTransfer(θ)  +  ∫₀^{θ_min} q
```

**Rejected: prove them equal.** They are *not* equal. `myersonTransfer` hard-codes
`θ_min = 0`, while the Master Theorem requires `θ_min > 0`, and the two differ by exactly the
rent conceded below `θ_min`. Asserting an equality would have required either weakening the
master theorem to `θ_min = 0` (destroying the FTC arguments, which need `θ_min > 0`) or
silently changing `myersonTransfer`. The shift *is* the bridge, and it is consistent with D5:
the abstract theory deliberately leaves the boundary rent free.

---

## D14 — Delete the `True := trivial` "failure" theorems
**Date:** 2026-07-13 · **Branch:** `surplus-order`

`failure_nonQuasilinear`, `failure_multiDimensional`, `failure_ironing` were each
`theorem … : True := trivial`.

**Rejected: keep them as placeholders.** A theorem whose statement is `True` proves nothing,
but it *looks* like a result — it appears in the declaration list, it type-checks, and it
makes the development seem to cover the failure cases when it does not. That is worse than
absence. They are now prose in §5.3 of `Corollaries.lean`, which is what they always were,
and the prose is sharper for being written against the current design (e.g. failure of SC
breaks `T`'s functoriality but *not* revenue equivalence).

---

## D15 — The transfer order was a **default**, not a belief. State its provenance honestly.
**Date:** 2026-07-14 · **Branch:** `surplus-order` · **Artifact:** the category-theory talk

D1 records *that* the transfer order fails and *why* (Mirrlees is concave in `y`). This entry
records where that order **came from**, because the exposition kept getting it wrong and the
next session will get it wrong again.

**The provenance is: a mechanism *is* the pair `⟨q, t⟩`, and a pair invites a componentwise
order.** Nobody chose `hTransf`. Nobody defended it. It is the order you write when the object
presents itself as two coordinates and nothing has ever asked which coordinate is the state
variable.

**Rejected: "economists believe that allocating more means charging more."** This was the
framing in the first draft of the talk, and it is **false as stated** — it would not survive a
question from the floor. Pointwise comparison of transfers *across two mechanisms* is not a
standard order in mechanism design at all; economists compare mechanisms by expected revenue,
or by Pareto dominance in utilities. The bundle-costs-more intuition is a fact about **one
agent facing one price schedule**, and the draft silently transplanted it to a comparison
**between mechanisms**. Do not reinstate this framing, however well it plays.

**Why the honest version is stronger.** "Economists believe a false thing" invites an argument
about what economists believe, and loses it — they do not believe it, they have never
considered it. "Here is a definition that constrains a literature and has never once been made
to justify itself" is unarguable, and it is what the development actually demonstrates. It also
explains why the error survived: **a componentwise order on a pair states no theorem, so it is
never checked.** It sits in a structure and silently constrains everything downstream. The only
reason it was ever read aloud is that a functor demanded to know what it said.

**How this was caught.** Not by Lean — by the user pressing on a sentence that *sounded* right.
Which is the same failure mode the project is about: plausibility is exactly what the kernel
refuses and prose accepts. Prose has no kernel. The docstring rule (D4) is the same lesson;
this is its second instance, and it now applies to the **paper**, not just the code.

---

## D16 — `A` needs only an order. Drop `AddCommGroup` and `IsOrderedAddMonoid`.
**Date:** 2026-07-17 · **Branch:** `surplus-order` · **Verified by:** deletion + `lake build`

Every declaration touching `A` carried `[AddCommGroup A]` and `[IsOrderedAddMonoid A]`. **Not
one proof used them.** Removed from all 27 binders across `Framework.lean` and
`MasterTheorem.lean`; `lake build` completes (2683 jobs), zero sorries, zero warnings, and
`revenueEquivalence`, `taxationPrinciple`, `allocCategory`, `mechCategory`, `T` and `adj_T_Q`
still rest on exactly `[propext, Classical.choice, Quot.sound]`.

**Where the binders came from.** The *spread monotonicity* field on `AllocHom`,
`Monotone (fun θ => r'.q θ - r.q θ)`, was the only consumer — it subtracts in `A`, so it needed
the group. That field was dropped when **Mech** moved to the surplus order (D1, D2), because
`T.map` then follows from single crossing alone. **The subtraction went away and the binder
stayed.** `AllocHom`'s sole field is now `∀ θ, r.q θ ≤ r'.q θ`, and `MechHom`'s two fields are
an inequality in `A` and an inequality in `ℝ`. A `Preorder` suffices. The surplus subtraction
`v (q θ) θ - t θ` is in `ℝ`, which is where the group instance was silently coming from all
along — never from `A`.

**Rejected: keep them as future-proofing / "they cost nothing".** They cost something specific
and they had already charged it. `MyersonSetting.lean` read: *"Using `ℝ` rather than
`Set.Icc 0 1` gives the `AddCommGroup` instance required by `AllocHom`."* So an **unused
typeclass dictated the modelling choice** — the Myerson allocation space is the reals because a
binder asked, and `[0,1]` is therefore enforced by hypothesis at call sites (`|a| ≤ 1` in
`myerson_lipschitz`) rather than by the type. A probability is not an abelian group; `[0,1]`
is not closed under addition. The requirement that forced ℝ was vacuous. Docstring corrected.

**Also rejected: infer it from the absence of `+` or `-` on `A` in the source.** That is the
token scan the project has already been burned by (`CLAUDE.md`), and it cannot see instance
resolution. The claim here rests on deletion and rebuild, and on nothing else.

**How this was caught.** Not by Lean — Lean was perfectly happy to carry a vacuous binder
forever. By the user asking, of a sentence in the talk, *"how is the probability of winning an
abelian group?"* The formalisation had been quietly answering *"it isn't — so I'll use ℝ"* for
months, and no build ever complained. **This is D15's lesson again, from the other side:** D15
was prose flattering a definition, this is a definition flattered by an unexamined constraint.
Both survived because nothing was ever obliged to state them out loud.

**Left open.** Whether `MyersonAlloc` should now *become* `Set.Icc 0 1` — only `Preorder` is
demanded, so it is newly possible, but `myersonValue` would need `θ * a.val` and every call
site shifts. **Untested. Do not assume it works.** See `TODO.md`.

---

## D17 — Two linters for statements that say nothing. Both advisory, neither a gate.
**Date:** 2026-07-17 · **Branch:** `surplus-order` · **File:** `Lean/Linters.lean`

D14 deleted three `theorem … : True := trivial` declarations that had made `Corollaries.lean`
look as though it covered the failure cases. **Nothing in the toolchain would have caught them.**
Tested: all 16 default `#lint` linters pass a `True` theorem in silence; `synTaut` fires only on
literal `e = e`. So the project's own worst empty statement was invisible to every check it had.

Two linters, deliberately of different kinds:

* **`linter.trueStatement`** — a real **compiler warning**, at elaboration, on any declaration
  whose conclusion is `True` (all leading `∀` stripped). Decidable and exact. Live on the whole
  library: `lake build` is clean, 2684 jobs, **zero false positives across 132 declarations**.
  Opt out with `set_option linter.trueStatement false in`.
* **`witnessless`** — an `@[env_linter]`, so it surfaces only under `lake exe runLinter`. Reports
  any theorem tagged `@[needs_witness]` with no `@[witness_for]` aimed at it.

**Rejected: make either one a hard gate (an error, or a `lake build` failure).** The `True` check
could be — it is exact. But a `True` statement is occasionally the honest placeholder, and a rule
that cannot be obeyed gets disabled wholesale, taking the useful signal with it. A warning is
read; an error in the way is silenced. The gate that already exists (zero sorries) is enforceable
because it is never *right* to leave a `sorry`. It is sometimes right to write `True`.

**Rejected: a linter that detects vacuity.** This is what one actually wants and it **cannot be
built**: satisfiability of a hypothesis set is undecidable. Anything claiming to do it is lying.
`witnessless` therefore checks a **weaker, honest thing** — that you *said* the hypotheses
deserved an instance and have not produced one. It is a checklist, not a proof.

**Rejected: fire `witnessless` on every theorem with hypotheses, no tagging needed.** That is the
version with no opt-in, and it would report essentially every lemma in the library. A linter that
fires on everything conveys nothing, and would be turned off within a day. Opt-in keeps the
signal where it was deliberately asked for — the headline theorems.

**The limit, stated so nobody mistakes these for safety.** Neither linter can tell you a statement
is *wrong*, only that it is shaped like nothing. D1 (a definition that was false), D7 (a
hypothesis false for every reserve-price auction) and D16 (a vacuous binder) would all pass both
in silence. The only test that found those was a human reading the statement, or deletion. **The
real defence against vacuity is instantiation** — `postedPrice_hasEnvelope`,
`postedPrice_lipschitz`, `postedPrice_hW` are what D7 was caught by, and `witnessless` only nags
you to write more of them.

**Cost.** `Framework.lean` now imports `Lean/Linters.lean`, so the whole chain depends on it — a
linter only runs in files that import it. That is a real coupling: the linter file must stay
cheap and must never fail to compile, or the entire library stops building.

---

## D18 — Give the Pages site a real Jekyll homepage rather than disabling `build-page`.
*Superseded by D23 (2026-11-30): the docs step was removed from CI.*
**Date:** 2026-07-17 · **Branch:** `surplus-order` · **Files:** `docs/Gemfile`,
`docs/_config.yml`, `docs/index.md`, `.gitignore`

CI (`lean_action_ci.yml` → `docgen-action@v1`) was failing at `bundle exec jekyll build` with
"Could not locate Gemfile or .bundle/ directory". `docgen-action` defaults to `build-page: true`,
`homepage: docs` — it runs Jekyll *inside* `docs/` to assemble a homepage, and expects that
folder to already be a Jekyll site. This repo's `docs/` held two hand-written static pages
(`functoriality-talk.html`, `dependency-graph.html`) and no Jekyll scaffolding at all, so the
build had nothing to work with.

Added the scaffold the action's README calls for (`jekyll new docs`, hand-written here — see
below): `docs/Gemfile` (`jekyll ~> 4.3`, `minima` theme, `jekyll-feed`), `docs/_config.yml`
(title/description, `theme: minima`), `docs/index.md` (a real landing page linking to the
doc-gen4 API docs at `docs/docs/`, the talk, and the dependency graph — plain relative hrefs, no
`baseurl`, to avoid the project-page-subpath footgun). `.gitignore` gained the Jekyll build
artifacts: `docs/_site/`, `docs/.jekyll-cache/`, `docs/.bundle/`, `docs/vendor/`.

**Rejected: `build-page: false`.** Simpler and zero-risk — skips the failing step entirely,
doc-gen4 API docs still build and deploy at `/docs/`. Rejected because it throws away the
homepage rather than fixing it, and the user asked for the Jekyll homepage specifically, not the
cheapest fix.

**Tested locally, 2026-07-17.** No Ruby was available in the environment that hand-wrote the
scaffold, so it was committed to record untested per the harness's honesty rule; the user then
installed Ruby (`apt-get install ruby-full build-essential zlib1g-dev`) and ran `bundle install`
+ `bundle exec jekyll build` against it directly — it built clean on the first try, no version
pin changes needed. `docs/Gemfile.lock` is the lockfile that build produced; it is **committed**,
not ignored, so CI resolves the exact gem versions that were actually tested rather than
whatever `jekyll ~> 4.3` / `minima ~> 2.5` happen to resolve to on a given run — the same
pin-together reasoning `lean-toolchain` and `lakefile.toml`'s Mathlib `rev` already follow.

**What is still untested.** The GitHub Actions run itself — `docgen-action`'s Ruby/Bundler
version could still differ from the local one, and `deploy-pages` has not been exercised. Push
and check `lean_action_ci.yml` before calling D18 closed.

**Addendum: the Ruby mismatch was real.** `docgen-action`'s runner pins Ruby 3.1.7. The lockfile
above was generated locally on Ruby 3.2.3 and resolved `public_suffix (7.0.5)`, which requires
Ruby >= 3.2 — exactly the disagreement this decision predicted, and it broke CI. Fixed by adding
`gem "public_suffix", "< 7.0"` to `docs/Gemfile` and regenerating with `bundle lock --update
public_suffix`; it resolved to `public_suffix (6.0.2)` (supports 3.1) with no `SolveFailure`,
i.e. no other pinned gem forces `>= 7`. Re-verified locally: `bundle install` and `bundle exec
jekyll build` both exit 0 on the new lockfile.

---

## D19 — Pin `docgen-action` to a Ruby-3.4 `main` commit; stop pinning gems down to a stale runner.
*Superseded by D23 (2026-11-30): the docs step was removed from CI.*
**Date:** 2026-07-18 · **Branch:** `master` · **Files:** `.github/workflows/lean_action_ci.yml`

`docgen-action@v1`'s runner pins **Ruby 3.1.7**. D18 already paid for this once (the
`public_suffix < 7.0` pin). It recurred: the Jekyll dependency `sass-embedded 1.101.0` (pulled
in transitively by `jekyll-sass-converter`) requires Ruby `>= 3.2`, so `bundle install` failed
on the runner with *"sass-embedded … requires ruby version >= 3.2, which is incompatible with the
current version, 3.1.7."* Upstream `docgen-action` fixed exactly this by moving its runner to
**Ruby 3.4** (`fix: update ruby-version (#27)`), but that change is on `main`, not in the `v1`
ref this repo used. Bumped the `uses:` to that commit
(`10db47458f91456d87804787d3dfcd914b9a19e3`). Ruby 3.4 satisfies `>= 3.2`, so no gem gymnastics.

**Rejected: pin `sass-embedded` down in `docs/Gemfile`** (the D18 pattern). It keeps the Ruby-3.1
runner and chases each gem that drops 3.1 support one at a time — and the `x86_64-linux-gnu`
native gems drop 3.1 *earlier* than other platforms, so the exact working version needs verifying
against rubygems every time. A losing maintenance position: the pins were only ever propping up an
outdated runner the upstream action has already retired.

**Rejected: `@main` (the branch).** Same Ruby fix, but a moving target — a later upstream commit
could change behaviour under us with no diff in this repo. Pinned to the specific commit SHA
instead, the same reproducibility reasoning as `lakefile.toml`'s Mathlib `rev` and the committed
`Gemfile.lock` (D18).

The `public_suffix < 7.0` pin from D18 is now **unnecessary** (Ruby 3.4 accepts `public_suffix
7.x`) but left in place — it is harmless and removing it is a separate, unforced change.

**Separately diagnosed, not fixed here: Pages *Source* is set to "Deploy from a branch."** The
run log showed *"The github-pages gem can't satisfy your Gemfile's dependencies"* — that error
comes from GitHub's built-in branch builder (legacy `github-pages` gem, Jekyll 3.9), not from
`docgen-action`. It explains both this failure and why the doc-gen4 API docs 404: the
Actions-based deploy is being ignored. **Source must be changed to "GitHub Actions"** in the repo
settings (UI-only, cannot be done from the tree) — but *after* this workflow goes green, or the
last-good homepage is dropped too.

---

## D20 — Port to Lean and Mathlib v4.35.0 and the module system; two `instance`s become `theorem`s
**Date:** 2026-11-01 · **Branch:** `master` · **Commits:** module system `266bfa8`, v4.35 `f203312`

Part of a workspace-wide port (13 Lean projects moved together; `docs/PLAN_lean_module_and_version_port.md` in the
workspace repo has the evidence). In this module:

- **Every Lean file is a `module`** (`public import`, `@[expose] public section`). `Linters.lean` is a `public meta section`
  and needs `public meta import Lean.Linter.Basic`; without it the module build fails. `private` was dropped from the two linter
  helpers; a later test showed that was not needed under `public meta section`, so it is harmless but could be restored.
- **`T_preservesColimits` and `Q_preservesLimits` are now `theorem`s, with the same types.** v4.35 rejects them as instances:
  their hypotheses (`hD`, `hdiff`, `L`, `hvLip`, `hW`, ...) cannot be inferred by typeclass search, so they never fired as
  instances. **Rejected: keep `instance`.** It no longer compiles, and nothing relied on instance resolution for them.
- **Four proofs changed, statements did not:** the derivative steps in `MirrleesSetting.lean` use `fun_div` instead of
  `div` with a `simp only [id]` step, `MyersonSetting.lean` uses `const_mul` for the integrability step.
- **Checked:** all 148 declarations have identical statements and axioms before and after, with only the standard three
  axioms; zero sorries; `lake build` green (2862 jobs).

`.lake/packages` is now a symlink to a Mathlib folder shared by all 13 projects; the old v4.30 packages are kept as
`.lake/packages-v4.30`. Rollback: `.local/lean-4.35-port-rollback.md` in the workspace repo.

---

## D21 — Descriptions of the adjunction brought in line with D3; `Unification.md` marked, not rewritten
**Date:** 2026-11-01 · **Branch:** `master`

After D1–D3 (2026-07-13) the Lean proved `T ⊣ Q`, but a number of texts kept the first formulation, `Q ⊣ T` with `T(q)` terminal.
**Why the direction is what it is:** The first version ordered the morphisms of Mech by transfer; making T a functor under that order needs v convex in the allocation, which Myerson's v = θ·a satisfies but Mirrlees' concave value does not (D1). Ordering by surplus V = v − t fixes it, and individual rationality V(θ_min) ≥ 0 then floors each fibre, so T(q) is the minimal-rent mechanism and arrows run out of it (D3).

**Fixed (comments and docstrings only; every statement unchanged):** the `Lean.lean` header and module table, the `Framework.lean`
header and its Lemma 1.8 comment (it is `T` that preserves colimits, `Q` that preserves limits, and both are proved in
`MasterTheorem.lean`), the `MasterTheorem.lean` header, and `docs/index.md`.

**Not rewritten: `Unification.md`.** Its framework differs from the Lean's (morphisms are type-space maps preserving transfers, not a thin
surplus order on a fixed type space), so a correct fix is a rewrite of §1.3, §4.2–4.4 and §7, not a relabel. It now opens with a status
notice and the affected statements carry markers.

**Not touched:** `docs/functoriality-talk.html` and `docs/dependency-graph.html` (finished pages; both already say `T ⊣ Q` or narrate
the flip), the Palomar copy `palomar-MD-adjoint-functor`, the old duplicate folder, and `lean_MirrleesWelfare`, which states `Q ⊣ T` for its
own restricted setting. Whether that is compatible with D1 is not settled here.

---

## D22 — `adj_T_Q` on all of Mech is vacuous for Myerson; the regular-subcategory form is not yet ported
**Date:** 2026-11-01 · **Branch:** `master`

`adj_T_Q` carries `hvLip` (one Lipschitz constant for every object) and `hW` (right-continuity of the envelope integrand at every object).
For `myersonValue` on `MyersonAlloc = ℝ` both are false: `no_uniform_lipschitz` (a constant mechanism at every level `a`, and `θ·a` is only
`|a|`-Lipschitz) and `no_uniform_hW` (`leftPostedPrice`, an IC-IR mechanism whose allocation is left-continuous at the reserve). Both are
proved, with only `propext`, `Classical.choice` and `Quot.sound`, in the Palomar copy at `4ee1a28` (checked 2026-11-01; that state builds on v4.30).
The Palomar copy therefore states the adjunction on the regular subcategories `AllocR`/`MechR` (`IsRegularAlloc` is a property of the
allocation alone, so it cuts both categories at once), and `Corollaries.myersonAdjunction` instantiates it.

**Rejected:** keeping the full-category statement as the headline. It type-checks but cannot be applied where the unification is supposed to
say something. Bounding `MyersonAlloc` to `Set.Icc 0 1` would repair `hvLip` only, not `hW`.

**Done now:** a caveat in the docstring of `adj_T_Q` (comment only; no statement changed). **Not done:** the port of the regular subcategories
(about 35 declarations: `AllocR`, `MechR`, `TR`, `QR` and their preservation theorems, `masterTheorem_rentExtraction`, the failure
cases), which needs the module system and v4.35 conversion and a statement-level comparison. Open in `TODO.md`.

**Resolved 2026-11-29:** the Palomar copy's development (state of its PR #8: regular subcategories, the `_impl` theorems, `ProductDecomposition`, `MonotoneResults`) replaced `Framework`, `MyersonSetting`, `MirrleesSetting`, `MasterTheorem` and `Corollaries` here. The full-category `adj_T_Q`, `masterTheorem_existence`/`_isomorphism`/`_transferInvariance`, `revenueEquivalence` and `taxationPrinciple` no longer exist under those names; their regular forms are `adj_T_Q_impl`, `masterTheorem_*_impl`, `revenueEquivalence_impl`, `taxationPrinciple_impl`. `hW`, `hint` and `cont` are gone: the envelope theorem holds for every monotone allocation (a.e. differentiability). Callers in `dialectica-mechanisms`, `dutch-power-markets`, `mechdesign-extensions` and `mechdesign-bridge` were adapted.

---

## Pending

*Nothing pending.* All phases of `PLAN.md` are complete; `TODO.md` lists only
non-committal ideas — including confirming D18/D19's CI fix (unpushed) and flipping the Pages
Source to "GitHub Actions" once the Action is green.

---

## D23 — Remove the docs and Pages step from CI
**Date:** 2026-11-30 · **Branch:** `master` · **Files:** `.github/workflows/lean_action_ci.yml`, `DECISIONS.md`, `TODO.md`

`Lean Action CI` failed at the `docgen-action` step on 2026-11-02 and again on the push of the Palomar port
(`49dce4c`, 2026-11-30). The `lean-action` build step before it passed both times, so the Lean code builds on the
runner. The cause of the docgen failure was not read (the logs are admin-only here). Palomar's copy of this
development had a docs job that ran out of memory on the same runner (many parallel `srcUri.github` jobs).

**Decision (Sander, 2026-11-30):** delete the `docgen-action` step, and with it the `pages: write` and
`id-token: write` permissions. CI now checks out the repository and runs `lean-action`, which builds the library.

**Consequences.** No API documentation and no Pages deployment from this repository. The `docs/` folder (the Jekyll
scaffold, `dependency-graph.html`, `functoriality-talk.html`) stays in the tree but nothing builds it. Do **not**
switch Settings → Pages → Source to "GitHub Actions" (the old `TODO.md` item): leave it or turn Pages off.

**Rejected: port Palomar's docs job** (a separate `docbuild` project, `DOCGEN_SRC=file`, `DISABLE_EQUATIONS=1`).
It would keep API docs but means maintaining a second Lake project and replacing the Pages deployment of D18/D19.
Can be revisited if the documentation is wanted again.

---

## D24 — Uniqueness up to rent as its own theorem
**Date:** 2026-12-25 · **Files:** `MasterTheorem.lean`, `README.md`, `TODO.md`

`masterTheorem_transferInvariance_impl` assumes equal rents. `envelope_transfer_shift` handles any rent, but it assumes
single crossing because it is stated relative to `T(r)`. The paper states the general comparison without single crossing.

**Decision:** add `transfer_sub_eq_rent_sub` (`t₁ - t₂ = V₂(θ_min) - V₁(θ_min)`) and its schedule form
`taxSchedule_sub_eq_rent_sub`, both proved from `surplus_split`. The Lipschitz hypothesis is on `r`, once, since both
mechanisms have that allocation.

**Rejected: generalising `masterTheorem_transferInvariance_impl` itself.** Its statement is advertised in the Palomar copy
(`Challenge.lean`, `comparator.json`) and its proof is the categorical one, through an isomorphism in **Mech**, which exists
only at equal rents. **Rejected: two applications of `envelope_transfer_shift`.** Shorter, but it brings in single crossing
and integrability, which the result does not need.
