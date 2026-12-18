-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeCornerProbe
public import TiltedIsing.Impl.Reference.PlaneCovarianceEntry
import TiltedIsing.Impl.RG.RouteBReferenceNativeProbeRows
import TiltedIsing.Impl.Reference.NativeColumnContactCharge
import TiltedIsing.Impl.Reference.PositionUndividedKinetic
import TiltedIsing.Impl.Reference.PlaneTrimLeaf

/-! # Fixed native corner words have a common plane limit -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The signed corner probe of a word inherits the neutral coordinate
mass bound in the same Haar and field units at every corner. -/
theorem routeB_nativeCornerProbe_pairedJetWord_enorm_le_mass
    (c L T : ℝ) [Fact (0 < T)] (n : ℤ × ℤ) (w : ℤˣ)
    (hn : n ∈ irModes c L) (hn₁ : n.1 = -1 ∨ n.1 = 0) (hn₂ : n.2 = -1 ∨ n.2 = 0)
    (a : ℂ) {f : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (κ ρ s : ℝ) [Fact (0 < s*T)] (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hπ : Real.pi / T ≤ s) :
    ‖nativeSourceProbe c L n w w (nativeSuccessorPairedJetWord c L T a β dirs U)‖ₑ ≤
      ENNReal.ofReal (2 * (L/T)^2 * ‖a‖⁻¹^2 / ρ^2) * nativeJetMass T κ ρ s s dirs U := by
  let p := irEquiv c L (⟨n, hn⟩, w)
  obtain ⟨_, hNeutral, hProbe⟩ := routeB_nativeDiagonalProbe_eq_neutralCoord c L T n w hn
  have hp : phiIdx p true ≠ phiIdx p false := (phiIdx_false_lt_true p).ne.symm
  have h := nativeNeutralCornerPair_coord_pairedJetWord_enorm_le_mass c L T a n n hn hn
    hn₁ hn₂ hn₁ hn₂ w w true false β dirs U T κ ρ s s 1 hκ hρ hs (by simpa using hπ)
    hp hNeutral
  rw [hProbe, LinearMap.smul_apply, smul_eq_mul,
    ite_eq_right (not_lt_of_ge (phiIdx_false_lt_true p).le), mul_neg, mul_one, neg_mul, enorm_neg]
  simpa only [one_pow, mul_one] using h

/-- A fixed pair word has the same period limit at all four available
corners. Derivative slots retain the corner mesh gain. -/
theorem routeB_nativeCornerPairWord_tendsto
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (L : ι → {x : ℝ // 0 < x}) (hL : Tendsto (fun i => (L i).val) l atTop)
    (D : AdaptedInfraredCutoffData) (w : ℤˣ) (a : ℂ)
    (n : ℤ × ℤ) (hn₁ : n.1 = -1 ∨ n.1 = 0) (hn₂ : n.2 = -1 ∨ n.2 = 0)
    (hn : ∀ᶠ i in l, n ∈ irModes (packet7InitialRadius D) (L i).val)
    (β : Fin 2 → Bool × Bool) (dirs : Fin 2 → List (Fin 2))
    (V : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure V.variation] :
    let c := packet7InitialRadius D
    let s := c/2
    let B := ((s : ℂ)⁻¹)^2 * a⁻¹^2
    Tendsto (fun i =>
      letI : Fact (0 < s * (L i).val) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) (L i).property⟩
      nativeSourceProbe c (L i).val n w w
        (nativeSuccessorPairedJetWord c (L i).val (s * (L i).val) a β dirs V)) l
      (𝓝 (if ordinaryJetOrder dirs = 0 then
        B * (∫ᵛ y, nativeUVLowestModeTest 0 w β y ∂[ContinuousLinearMap.mul ℝ ℂ; V])
        else 0)) := by
  intro c s B
  let T i := s * (L i).val
  have hs : 0 < s := half_pos (packet7InitialRadius_pos D)
  have hT : Tendsto T l atTop := (tendsto_const_mul_atTop_of_pos hs).mpr hL
  by_cases hdirs : ordinaryJetOrder dirs = 0
  · rw [if_pos hdirs]
    have hd : dirs = fun _ => [] := funext ((ordinaryJetOrder_eq_zero_iff dirs).mp hdirs)
    subst dirs
    have hvar : Tendsto (fun _ : ι => VectorMeasure.etvDist V V) l (𝓝 0) := by
      simpa only [VectorMeasure.etvDist_self]
        using (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℝ≥0∞)) l (𝓝 0))
    refine ((routeB_nativeCornerPairing_tendsto_of_variation T hT n w β
      (fun _ => V) V hvar).const_mul B).congr' ?_
    filter_upwards [hn] with i hi
    letI : Fact (0 < T i) := ⟨mul_pos hs (L i).property⟩
    change B * (∫ᵛ y, routeBNativeCornerModeTest (T i) n w β y
        ∂[ContinuousLinearMap.mul ℝ ℂ; V]) = _
    have hRatio : ((L i).val : ℂ) / (T i : ℂ) = (s : ℂ)⁻¹ := by
      dsimp only [T]
      rw [Complex.ofReal_mul, div_mul_eq_div_div_swap, div_self
        (Complex.ofReal_ne_zero.mpr (L i).property.ne'), one_div]
    rw [routeB_nativeCornerProbe_word_eq c (L i).val (T i) n hi a w β V, hRatio]
  · rw [if_neg hdirs]
    let C : ℝ := 2 * s⁻¹^2 * ‖a‖⁻¹^2
    have hπ : Tendsto (fun i => Real.pi / T i) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop hT
    have hLimit : Tendsto (fun i => C * (Real.pi / T i)^ordinaryJetOrder dirs *
        V.variation.real univ) l (𝓝 0) := by
      simpa only [zero_pow hdirs, mul_zero, zero_mul] using
        ((hπ.pow (ordinaryJetOrder dirs)).const_mul C).mul_const (V.variation.real univ)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hLimit
    filter_upwards [hn] with i hi
    letI : Fact (0 < T i) := ⟨mul_pos hs (L i).property⟩
    let p := irEquiv c (L i).val (⟨n, hi⟩, w)
    obtain ⟨_, hNeutral, hProbe⟩ :=
      routeB_nativeDiagonalProbe_eq_neutralCoord c (L i).val (T i) n w hi
    have hp : phiIdx p true ≠ phiIdx p false := (phiIdx_false_lt_true p).ne.symm
    have hNorm := nativeNeutralCornerPair_coord_pairedJetWord_norm_le c (L i).val (T i)
      a n n hi hi hn₁ hn₂ hn₁ hn₂ w w true false β dirs V hp hNeutral
    have hRatio : (L i).val / T i = s⁻¹ := by
      dsimp only [T]
      rw [div_mul_eq_div_div_swap, div_self (L i).property.ne', one_div]
    rw [hRatio] at hNorm
    rw [hProbe, LinearMap.smul_apply, smul_eq_mul, norm_mul, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (L i).property,
      ite_eq_right (not_lt_of_ge (phiIdx_false_lt_true p).le), norm_neg, norm_one, mul_one]
    exact hNorm

end TiltedIsing.Impl.Reference.Packet7R1
