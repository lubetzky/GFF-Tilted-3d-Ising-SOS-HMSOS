-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepSlowOutputClauses
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSignedTranslation
public import TiltedIsing.Impl.RG.TorusFirstStepTwistedKernels
import Mathlib.Tactic

/-! # Signed fixed-root first-step convergence, Theorem 5.15 [`thm:torus-first-step`] -/

public section
open Classical Filter
open scoped BigOperators ENNReal Topology
namespace TiltedIsing.Impl.RG
open Lozenge Grassmann
variable [LinearOrder FieldOccurrence]

/-- A local lift of both colours of the actual quotient position space. -/
structure TorusFirstStepLocalLift (T : RGTorusShape) where
  lift : QuotientHexVertex (rgPeriodLattice T.basis) → HexVertex
  project_lift : ∀ q,
    (QuotientAddGroup.mk' (rgPeriodLattice T.basis) (lift q).1, (lift q).2) = q

/-- The local gauge multiplies black fields by the orientation character
and the common white-mode normalization, and white fields by the inverse
character. The coordinate reflection is the one in the bulk first step. -/
@[expose] noncomputable def torusFirstStepLocalGauge
    (y : Fin 3 → ℂ) (v : HexVertex) : ℂ :=
  let phase := torusFirstStepOrientationCharacter y (torusFirstStepModeCoordinates v.1)
  if v.2 then torusFirstStepModeGauge y * phase else phase⁻¹

/-- The vertex phase of a lifted physical output: the fixed planar
colour sign (`-1` on a black output, `1` on a white one) times the local
twist gauge. This is the output convention of the torus image
contract (the `torusFirstStepImageVertexPhase`, written with the
same expression); without the colour sign the actual connected pieces
with odd black degree converge to minus the planar coefficient (see
`torusFirstStep_actualCommonPiece_rawGauge_separated`). -/
@[expose] noncomputable def torusFirstStepLiftPhase
    (y : Fin 3 → ℂ) (v : HexVertex) : ℂ :=
  (if v.2 then -1 else 1) * torusFirstStepLocalGauge y v

/-- The bulk occurrence of a lifted physical output. The signed bulk
kernel labels an output leg by the colour of the input field to which it
attaches, the opposite physical colour (the 
`torusFirstStepImageOutputOccurrence`, written with the same expression,
and `torusFirstStep_bulkWindowOutput_eq_outputOccurrence`). -/
@[expose] def torusFirstStepLiftOccurrence (v : HexVertex) : FieldOccurrence :=
  firstTreePlanarOccurrence (v.1, !v.2)

/-- Lift a site polynomial to the local planar chart, in the output
convention of the bulk kernel: each physical generator goes to the bulk
occurrence of the opposite colour, with its vertex phase. Exterior
algebra transport includes the sign of reordering the generators. -/
@[expose] noncomputable def torusFirstStepLiftPolynomial
    (T : RGTorusShape) (L : TorusFirstStepLocalLift T) (y : Fin 3 → ℂ) :
    Algebra (torusFirstStepSiteCount T) →ₐ[ℂ]
      ExteriorAlgebra ℂ (FieldOccurrence →₀ ℂ) :=
  ExteriorAlgebra.map ((Pi.basisFun ℂ (Fin (2 * torusFirstStepSiteCount T))).constr ℂ
    fun i => let v := L.lift (torusFirstStepSupportVertex T i)
      Finsupp.single (torusFirstStepLiftOccurrence v) (torusFirstStepLiftPhase y v))

/-- The spatial coefficients are the signed sum of the actual connected
terms in the common planar chart. -/
@[expose] noncomputable def torusFirstStepLiftCoefficient
    (T : RGTorusShape) (L : TorusFirstStepLocalLift T) (y : Fin 3 → ℂ)
    (terms : ℕ → Algebra (torusFirstStepSiteCount T))
    (S : Finset FieldOccurrence) : ℂ :=
  ∑' r, initialEndpoint_exteriorBasis.coord S (torusFirstStepLiftPolynomial T L y (terms r))

/-- The anchored torus kernel norm on the quotient, with the same
degree weight as the bulk first step. -/
@[expose] noncomputable def torusFirstStepRootedKernelNorm
    (T : RGTorusShape) (a c : ℝ)
    (terms : ℕ → Algebra (torusFirstStepSiteCount T))
    (root : Fin (2 * torusFirstStepSiteCount T)) : ℝ≥0∞ :=
  ∑ U : Finset (Fin (2 * torusFirstStepSiteCount T)),
    if root ∈ U then ENNReal.ofReal
      (‖∑' r, (monomialBasis _).coord U (terms r)‖ * c^U.card *
        Real.exp (a * torusFirstTreesQuotientTreeLength (rgPeriodLattice T.basis)
          (fun i => (torusFirstStepSupportVertex T i).1) U)) else 0

/-- At fixed temperature and on a fixed source polydisc, every finite
planar chart eventually embeds. For every root, the local-gauge signed
coefficients tend to the bulk coefficients in each smaller spatial
norm, uniformly over the allowed twists and the smaller source disc.
The comparison uses the output convention
(`torusFirstStepLiftPhase`, `torusFirstStepLiftOccurrence`).

Here `bulk` is the signed bulk first-step kernel at the same cutoff,
`terms` is the site representative in `TorusFirstStepSlowOutputClauses`,
and the finite index type `J` is the fixed source set. -/
@[expose] noncomputable def TorusFirstStepFixedRootOutputClauses
    {J : Type} [Fintype J] (T : ℕ → RGTorusShape) (a c R : ℝ)
    (lift : FieldOccurrence → ∀ N, TorusFirstStepLocalLift (T N))
    (bulk : (J → ℂ) → Finset FieldOccurrence → ℂ)
    (terms : ∀ N, (Fin 3 → ℂ) → (J → ℂ) → ℕ → Algebra (torusFirstStepSiteCount (T N))) : Prop :=
  ∀ root,
    (∀ v : HexVertex, ∀ᶠ N in atTop,
      (lift root N).lift ((QuotientAddGroup.mk' (rgPeriodLattice (T N).basis) v.1), v.2) = v) ∧
    ∀ a' ρ : ℝ, 0 < a' → a' < a → 0 ≤ ρ → ρ < R →
    Tendsto (fun N =>
      ⨆ (y : {y : Fin 3 → ℂ // y 0 = 1 ∧ ‖y 1‖ = 1 ∧ ‖y 2‖ = 1})
        (A : {A : J → ℂ // ∀ e, ‖A e‖ ≤ ρ}),
        ∑' S : Finset FieldOccurrence, if root ∈ S then ENNReal.ofReal
          (‖torusFirstStepLiftCoefficient (T N) (lift root N) y.val (terms N y.val A.val) S
            - bulk A.val S‖ * c^S.card * Real.exp (a' * anchoredTreeLength S)) else 0)
      atTop (𝓝 0)

/-- The physical edge of the fixed bulk source label. -/
@[expose] def torusFirstStepSourceEdge (e : FirstSourceEdge) : HexVertex × HexVertex :=
  (blackVertex e.1, whiteVertex (honeycombNeighborCoord e.1 e.2))

/-- Project precisely the fixed source set. If two source labels agree
on the quotient the exponents add in the original edge source. -/
@[expose] noncomputable def torusFirstStepProjectSources
    (T : RGTorusShape) (J : Finset FirstSourceEdge)
    (A : J → ℂ) (edge : RGTorusEdgeOrbit T) : ℂ :=
  ∑ e : J, if rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val) = edge then A e else 0

/-- Absolute marked Taylor mass in the quotient norm. Each coefficient
already includes the source Taylor factorials. The spatial footprint retains
the endpoints of every active source, including when the field support is empty. -/
@[expose] noncomputable def torusFirstStepMarkedSourceNorm
    (T : RGTorusShape) (J : Finset FirstSourceEdge) (a c ρ : ℝ)
    (K : Finset (Fin (2 * torusFirstStepSiteCount T)) → (J →₀ ℕ) → ℂ)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) : ℝ≥0∞ :=
  ∑ U : Finset (Fin (2 * torusFirstStepSiteCount T)), ∑' m : J →₀ ℕ,
    let edges := m.support.image (fun e => rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val))
    let footprint := U.image (torusFirstStepSupportVertex T) ∪ rgTorusEdgeFamilySupport edges
    if root ∈ footprint then
      ENNReal.ofReal (‖K U m‖ * ρ^(m.sum fun _ k => k) * c^U.card *
        Real.exp (a * torusFirstTreesQuotientTreeLength (rgPeriodLattice T.basis)
          Prod.fst footprint))
    else 0

/-- The clauses at fixed temperature and coefficient input from
Theorem 5.15 [`thm:torus-first-step`]. They tie the signed expansion on every slow carrier to the
convergence of its spatial representatives and to the signed bulk first
step at the same cutoff. The prefactors and radii are chosen before N,
the twist, the root, and the values of the fixed finite source family. -/
@[expose] noncomputable def TorusFirstStepPhysicalOutputClausesAt
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (T : ℕ → RGTorusShape) (hT : ∀ N, T N ∈ F.tori)
    (D : TorusFirstStepCutoff) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ HexCoord) (a c R C δ : ℝ) (J : Finset FirstSourceEdge)
    (lift : FieldOccurrence → ∀ N, TorusFirstStepLocalLift (T N))
    (terms : ∀ N, (Fin 3 → ℂ) → (J → ℂ) → ℕ →
      Algebra (torusFirstStepSiteCount (T N))) : Prop :=
  let bulk := fun (A : J → ℂ) =>
    initialEndpoint_signedEffectiveKernel (firstSourceFiniteInputMap J)
      (firstSourceCombinedCoefficient Q D.cutoff.weights (fun _ => 1)
        (fun edge => ∑ e : J, if torusFirstStepSourceEdge e.val = edge then A e else 0)
        J (fun e => if h : e ∈ J then A ⟨e,h⟩ else 0) ∘ firstSourceFiniteInputMap J)
      L M D.cutoff D.profile.toFun D.cutoff.d.val sites
  (∀ N y, y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
    ∃ K : Finset (Fin (2 * torusFirstStepSiteCount (T N))) → (J →₀ ℕ) → ℂ,
    ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ R → ∀ A : J → ℂ, (∀ e, ‖A e‖ ≤ ρ) →
      ∃ scalar V, TorusFirstStepSlowOutputClauses F β ξ (hT N) D.cutoff y
        (torusFirstStepProjectSources (T N) J A) (terms N y A) scalar V ∧
        ‖scalar‖ ≤ C * δ * torusFirstStepSiteCount (T N) + C * ρ * J.card ∧
        (∀ root, torusFirstStepRootedKernelNorm (T N) a c (terms N y A) root ≤
          ENNReal.ofReal (C * (δ + ρ))) ∧
        (∀ U, HasSum (fun m : J →₀ ℕ => K U m * ∏ e ∈ m.support, A e ^ m e)
          (∑' r, (monomialBasis _).coord U (terms N y A r))) ∧
        (∀ root, torusFirstStepMarkedSourceNorm (T N) J a c ρ K root ≤
          ENNReal.ofReal (C * (δ + ρ)))) ∧
  TorusFirstStepFixedRootOutputClauses T a c R lift bulk terms

end TiltedIsing.Impl.RG

/-!
## Statement, Theorem 5.15 [`thm:torus-first-step`]

```lean
@[expose] noncomputable def TorusFirstStepPhysicalOutputClausesAt
 {Ξ : Type} [TopologicalSpace Ξ] {F: RGAdmissible Ξ}
 {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
 (Q: RGCoefficientSplitCertificate F β hβ ξ hξ)
 (T: ℕ → RGTorusShape) (hT: ∀ N, T N ∈ F.tori)
 (D: TorusFirstStepCutoff) (L: ℕ+) (M: Dimers.PlaneHoneycombMatching)
 (sites: ℕ ≃ HexCoord) (a c R C δ : ℝ) (J: Finset FirstSourceEdge)
 (lift: FieldOccurrence → ∀ N, TorusFirstStepLocalLift (T N))
 (terms: ∀ N, (Fin 3 → ℂ) → (J → ℂ) → ℕ →
 Algebra (torusFirstStepSiteCount (T N))): Prop :=
 let bulk := fun (A: J → ℂ) =>
 initialEndpoint_signedEffectiveKernel (firstSourceFiniteInputMap J)
 (firstSourceCombinedCoefficient Q D.cutoff.weights (fun _ => 1)
 (fun edge => ∑ e: J, if torusFirstStepSourceEdge e.val = edge then A e else 0)
 J (fun e => if h: e ∈ J then A ⟨e,h⟩ else 0) ∘ firstSourceFiniteInputMap J)
 L M D.cutoff D.profile.toFun D.cutoff.d.val sites
 (∀ N y, y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
 ∃ K: Finset (Fin (2 * torusFirstStepSiteCount (T N))) → (J →₀ ℕ) → ℂ,
 ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ R → ∀ A: J → ℂ, (∀ e, ‖A e‖ ≤ ρ) →
 ∃ scalar V, TorusFirstStepSlowOutputClauses F β ξ (hT N) D.cutoff y
 (torusFirstStepProjectSources (T N) J A) (terms N y A) scalar V ∧
 ‖scalar‖ ≤ C * δ * torusFirstStepSiteCount (T N) + C * ρ * J.card ∧
 (∀ root, torusFirstStepRootedKernelNorm (T N) a c (terms N y A) root ≤
 ENNReal.ofReal (C * (δ + ρ))) ∧
 (∀ U, HasSum (fun m: J →₀ ℕ => K U m * ∏ e ∈ m.support, A e ^ m e)
 (∑' r, (monomialBasis _).coord U (terms N y A r))) ∧
 (∀ root, torusFirstStepMarkedSourceNorm (T N) J a c ρ K root ≤
 ENNReal.ofReal (C * (δ + ρ)))) ∧
 TorusFirstStepFixedRootOutputClauses T a c R lift bulk terms
```

* `Q` fixes the actual bulk coefficient input at the chosen β and ξ;
 `D` is shared by the signed bulk kernel and all the slow outputs.
* `N,y,ρ,A` index the torus, unit twists and the fixed finite polydisc.
 The coefficients for all assignments in that polydisc have one Taylor
 expansion for each N and y. Distinct orders of a source remain present
 as its original Taylor multi-index multiplicity.
* The normalized slow identity is `TorusFirstStepSlowOutputClauses`.
 The scalar and nonconstant bounds use the quotient support and the
 torus volume. `torusFirstStepMarkedSourceNorm` includes the source
 edge endpoints and the empty-field terms.
* `TorusFirstStepFixedRootOutputClauses` gives convergence at every
 root in every smaller positive spatial norm and source polydisc
 by one limit uniform in the allowed twists and assignments.
* Output convention: a physical generator at
 the lifted vertex `v` is compared with the bulk occurrence
 `firstTreePlanarOccurrence (v.1, !v.2)` and carries the phase
 `(if v.2 then -1 else 1) * torusFirstStepLocalGauge y v`. These are,
 expression for expression, the `torusFirstStepImageOutputOccurrence`
 and `torusFirstStepImageVertexPhase`. The earlier encoding (same-colour
 occurrence, no colour sign) is the raw convention that the 
 `torusFirstStep_actualCommonPiece_rawGauge_separated` separates from the
 planar coefficient, so the earlier clause was false for the actual
 first-step terms whenever a nonzero planar coefficient has odd black
 degree. `CoefficientRgTorusFirstStepRootedLimit` states the same
 limit through a pinned section.
-/
