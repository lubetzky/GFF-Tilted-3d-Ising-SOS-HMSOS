-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVTaggedNativeRootProfileGeneral
import Mathlib.Tactic

/-! # The long tagged native mass at a raw outgoing pin, all positive degrees

The regular lower length of a history is paid by the exponential reserve of the profile, so the
histories of regular length at least `R` carry the factor `exp(-a sqrt(s R))`. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51
open scoped ENNReal

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" => Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- Markov step on the exponential reserve: the part of a nonnegative series where the length `ℓ`
is at least `R` is at most `exp(-a sqrt(s R))` times the series weighted by `exp(a sqrt(s ℓ))`. -/
theorem uvTuple_long_tsum_le_of_exp_weight {ι : Type*} (w : ι → ℝ≥0∞) (ℓ : ι → ℝ)
    {a s : ℝ} (R : ℝ) (ha : 0 ≤ a) (hs : 0 ≤ s) :
    ∑' j, (if R ≤ ℓ j then w j else 0) ≤
      ENNReal.ofReal (Real.exp (-(a * Real.sqrt (s * R)))) *
        ∑' j, w j * ENNReal.ofReal (Real.exp (a * Real.sqrt (s * ℓ j))) := by
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun j => ?_
  by_cases hj : R ≤ ℓ j
  · rw [ite_eq_left hj]
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (-(a * Real.sqrt (s * R)))) *
        ENNReal.ofReal (Real.exp (a * Real.sqrt (s * ℓ j))) := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
      have : Real.sqrt (s * R) ≤ Real.sqrt (s * ℓ j) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hj hs)
      nlinarith [mul_le_mul_of_nonneg_left this ha]
    calc w j = w j * 1 := (mul_one _).symm
      _ ≤ w j * (ENNReal.ofReal (Real.exp (-(a * Real.sqrt (s * R)))) *
          ENNReal.ofReal (Real.exp (a * Real.sqrt (s * ℓ j)))) := mul_le_mul' le_rfl h1
      _ = _ := by ring
  · rw [ite_eq_right hj]
    exact bot_le

/-- The original regular long mass of every positive degree on a tagged covariance, with one raw
outgoing site fixed. The histories of regular length at least `R` carry the decay
`exp(-a sqrt(s R))` times the cap of the root profile (the cap of the tuple lemma, summed against
the line mass `g`); the weight of a history is `t^degree`, `t` entering only the activity reserve
`η + 2 t (4e⁴) + 2 v ≤ rate`. -/
theorem uvTaggedNative_longMass_le_of_quotientMass_and_incidentCap_allDegrees
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (w : LiquidHoneycombWeights)
    (hw : cut.cutoff.weights = w) (r : ℝ) (hr : r ≠ 0)
    (hsep : 6 * cut.cutoff.d.val <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖)
    (z : ℂ)
    (hslow : ∀ i, physicalTorusUVIntegratedDiagonal G O 0 i ≠ 0 →
      0 < torusFirstStepActualModeCutoff cut.cutoff G.twist (G.grid i).2⁻¹)
    (E : Finset CoefficientRgEdge)
    (chart : ∀ p : TorusFirstTreesInput T J[T,E], Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    {η A₀ M s t sMax a v rate Lfast : ℝ}
    (hη : 0 < η) (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η/4) (hM : 0 ≤ M)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hsMax : s ≤ sMax) (ha : 0 ≤ a) (hv : 0 < v)
    (hreserve : η + 2*(t*(4 * Real.exp 4)) + 2*v ≤ rate)
    (g : Pt → ℝ) (hg : ∀ z, 0 ≤ g z) (hgs : Summable g)
    (root : X[T]) (δ₀ : ℝ≥0∞) (R : ℝ) :
    let C := uvTaggedSiteCovariance G S O cut r G.sites z
    let symbol := uvTaggedNativeFastSample G S O z
    let χs := AddChar (HexCoord ⧸ Γ[T]) ℂ
    let δ := ENNReal.ofReal (Real.exp (a^2 * sMax / (2*η))) * δ₀
    let L := ENNReal.ofReal (32 * Real.exp 4 * Lfast)
    (Fintype.card X[T] : ℝ)⁻¹ * (∑ χ : χs, ‖symbol χ‖) ≤ M →
    (Fintype.card X[T] : ℝ)⁻¹ * (∑ χ : χs,
      ‖kasteleynSymbol w (torusFirstStepActualModeMomentum G.twist χ) *
        symbol χ - 1‖) ≤ A₀ →
    (∀ p tag, vacuumTorusEndpointSplitMass Q hT w G.twist tag p ≠ 0 →
      ‖((chart p tag).patchMatrix w G.twist).det‖ ≠ 0) →
    (let f (q : HexCoord ⧸ Γ[T]) := (Fintype.card X[T] : ℂ)⁻¹ *
        ∑ χ : χs, symbol χ * χ (-q)
     firstStepTorusWeightedNorm Γ[T] (a * Real.sqrt s) f ≤ Lfast) →
    (∀ x, (∑' p : TorusFirstTreesInput T J[T,E], if x ∈ torusFirstTreesInputSupport p ∧ p.isLeft then
      ENNReal.ofReal (Real.exp (rate * vacuumTorusInputSize p)) *
        ENNReal.ofReal (uvUnaryTorusPatchActivity Q hT w G.twist η M chart p)
      else 0) ≤ δ₀) →
    let P (k : ℕ) (q : Fin (k+1) → TorusFirstTreesSmallPattern D T) :
        Fin (k+1) → TorusFirstTreesInput T J[T,E] := fun i => .inl (q i).val
    let A := Σ k : ℕ, Σ q : Fin (k+1) → TorusFirstTreesSmallPattern D T,
      {h : UVNativeTupleHistory (P k q) // 0 < h.degree}
    ∀ (slot : ∀ j : A, Fin j.2.2.val.degree),
      (∑' j : A, if R ≤ j.2.2.val.regularLength D hT j.2.1 then
        ((ENNReal.ofReal (t^j.2.2.val.degree) *
          ‖physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C (Fin.elim0 : Fin 0 → E)
            (j.2.2.val.assign (n := 1) (fun _ => 0)) Fin.elim0‖ₑ) *
          ENNReal.ofReal (vacuumShortQuotientLine T g (j.2.2.val.emitter (slot j)).2.1 root))
        else 0) ≤
        ENNReal.ofReal (Real.exp (-(a * Real.sqrt (s * R)))) *
          ((δ / (1-4*(L*δ/ENNReal.ofReal v))) * ENNReal.ofReal (4 * ∑' z, g z)) := by
  intro C symbol χs δ L hspec hstencil hdet hfast hsite P A slot
  have hprof := uvTaggedNative_rootProfile_le_of_quotientMass_and_incidentCap_allDegrees Q hT G cut S O
    w hw r hr hsep z hslow E chart hy₀ hy₁ hy₂ hη hA₀ hA₀η hM hs ht hsMax ha hv hreserve g hg hgs
    root δ₀ hspec hstencil hdet hfast hsite slot
  refine le_trans (uvTuple_long_tsum_le_of_exp_weight _ (fun j : A => j.2.2.val.regularLength D hT j.2.1)
    R ha hs) (mul_le_mul' le_rfl (le_trans (le_of_eq (tsum_congr fun j => ?_)) hprof))
  ac_rfl

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
