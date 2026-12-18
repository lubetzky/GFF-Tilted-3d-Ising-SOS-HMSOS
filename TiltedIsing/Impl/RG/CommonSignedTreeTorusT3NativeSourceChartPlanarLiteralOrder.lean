-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarOrderReadout
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarRawAlternation
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarWordSeries
import Mathlib.Tactic

/-! # Signed planar colour sums on the literal bulk and sourced inputs -/

public section

namespace TiltedIsing.Impl.RG

open Transfer
open scoped ENNReal

/-- The allocation readout is the literal normalized difference of planar
orders with the unary carry read in exterior coordinates. -/
theorem sourcedPlanarAllocations_eq_literalOrder_of_pinned_norm_and_ordinaryWickBudget
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {n m : ℕ}
    (e : Fin m → ℤ × ℤ) (hm : 0 < m)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ c ρ cg c₁ cΓ P : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hρ : 0 < ρ)
    (hcg : 0 < cg) (hc₁ : 0 ≤ c₁) (hcost : cΓ ≤ cg) (hP : 0 ≤ P)
    (hg : SourceRGShellBounds D k (κ + c) c₁ cΓ g) (ζ : ℂ) (hζ : ζ ≠ 0)
    (V : JetKernel D.shell.p) (S : SourceRGRawKernel)
    (hn : Even (n + 2)) (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → (ℤ × ℤ) ⧸ Γ)
    {E : Finset CoefficientRgEdge} (input : CoefficientRgFiniteSource E → SourceRGRawKernel)
    (h₀ : input 0 = V.value) (R : NNReal) :
    let s := infraredScale D.shell k
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let G := finiteVolumeBBFLiftedUnitPairing D τ g s cg
    let C := sourceRGShellPairing D g
    V.FiniteAt (κ + c) ρ s →
    planarSourcedJetRowNorm e (fun f => S (f + 2)) 2 (κ + c) ρ s < ⊤ →
    (∀ l b, ‖G l b‖ * jetKernelOneStepLineWeight (κ + c) s (l.2 - b.2) ≤ P) →
    (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)) + 4 * ((5 / 4 : ℝ) * (Real.sqrt cg / ρ)) ≤ 1 →
    (c₁ / cg) * (V.normAt (κ + c) ρ s).toReal +
      (s ^ 2 * P) * (planarSourcedJetRowNorm e (fun f => S (f + 2)) 2 (κ + c) ρ s).toReal ≤ 1 →
    SourceRGOrdinaryWickWordBudget C input ρ s ζ R →
    let Y := HmsosSampledShellPositionLifts Γ x
    let z (v : Y) := ζ⁻¹ ^ ((n + 2) / 2) * ∏ j, χ (α j) (v.val j)
    let A (r : ℕ) := Finset.univ.erase (fun _ : Fin (r + 1) => false)
    let row (r : ℕ) (v : Y) (d : JetKernelOneStepColorDatum (r + 1))
        (a : Fin (r + 1) → Bool) :=
      sourceRGRawColorContraction C (r + 1) d (fun i => if a i then S else V.value) (n + 2) α v.val
    ∀ (r : ℕ) (v : Y),
      (∑' d, ∑ a ∈ A r, (((r + 1).factorial : ℂ)⁻¹ * ζ⁻¹ ^ ((n + 2) / 2)) *
        ((∏ j, χ (α j) (v.val j)) * row r v d a)) =
      z v * (hmsosSampledShell_planarRawOrder C (sourceRGRawAdd V.value S) r (n + 2) α v.val -
        hmsosSampledShell_planarRawOrder C V.value r (n + 2) α v.val) +
      if r = 0 then z v * (jetKernelOneStepAlternating (S (n + 2)) α v.val - S (n + 2) α v.val)
      else 0 := by
  classical
  intro s τ χ G C hV hS hPoint hReserve hSmall hWick Y z A row
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let cfac (r : ℕ) := ((r + 1).factorial : ℂ)⁻¹
  let A (r : ℕ) := Finset.univ.erase (fun _ : Fin (r + 1) => false)
  let row (r : ℕ) (v : Y) (d : JetKernelOneStepColorDatum (r + 1)) (a : Fin (r + 1) → Bool) :=
    sourceRGRawColorContraction C (r + 1) d (fun i => if a i then S else V.value) (n + 2) α v.val
  let scaled (r : ℕ) (v : Y) (d : JetKernelOneStepColorDatum (r + 1)) :=
    ∑ a ∈ A r, (cfac r * ζ⁻¹ ^ ((n + 2) / 2)) *
      ((∏ j, χ (α j) (v.val j)) * row r v d a)
  have hsum : (∀ r, Summable (fun p : Y × JetKernelOneStepColorDatum (r + 1) =>
      ‖scaled r p.1 p.2‖)) ∧
      Summable (fun p : Y × ℕ => ‖∑' d, scaled p.2 p.1 d‖) :=
    sourcedPlanarWord_order_summable_of_pinned_norm Γ e hm D k g θ hθ κ c ρ cg c₁ cΓ P
      hκ hc hρ hcg hc₁ hcost hP hg ζ hζ V S α x hV hS hPoint hReserve hSmall
  have hχ (l : JetLeg) (y : ℤ × ℤ) : χ l y ≠ 0 := by
    dsimp only [χ]
    split_ifs <;> exact (AddChar.val_isUnit _ _).ne_zero
  have hScale (r : ℕ) (v : Y) (d : JetKernelOneStepColorDatum (r + 1)) :
      scaled r v d = (z v * cfac r) * ∑ a ∈ A r, row r v d a := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by dsimp only [z]; ring
  have hRows (r : ℕ) (v : Y) : Summable (fun d => ∑ a ∈ A r, row r v d a) := by
    have hz : z v ≠ 0 := mul_ne_zero (pow_ne_zero _ (inv_ne_zero hζ))
      (Finset.prod_ne_zero_iff.mpr (fun _ _ => hχ _ _))
    have hfac : cfac r ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have h := ((hsum.1 r).prod_factor v).of_norm
    change Summable (scaled r v) at h
    rw [show scaled r v = _ from funext (hScale r v)] at h
    exact (summable_mul_left_iff (mul_ne_zero hz hfac)).mp h
  have hDiff (r : ℕ) (v : Y) (d : JetKernelOneStepColorDatum (r + 1)) :
      sourceRGRawColorContraction C (r + 1) d (fun _ => sourceRGRawAdd V.value S) (n + 2) α v.val -
        sourceRGRawColorContraction C (r + 1) d (fun _ => V.value) (n + 2) α v.val =
        ∑ a ∈ A r, row r v d a :=
    d.rawCentered_eq_allocations_of_pinned_norm Γ e hm D k g θ hθ κ c ρ cg c₁ cΓ P
      hκ hc hρ hcg hc₁ hcost hP hg V S (n + 2) α v.val hV hS hPoint (fun a y => by
        have h := hWick.rawFastRow_summable C input d a y
        rwa [h₀] at h)
  intro r v
  change (∑' d, scaled r v d) = _
  cases r with
  | succ r =>
    have hBulk := hWick.rawBranchColours_summable C input hρ hs hζ R (n + 2) α v.val r
    rw [h₀] at hBulk
    have hEq := sourcedPlanarBranch_eq_allocationSum_of_summable C r (n + 2) V.value S
      α v.val (z v) hBulk (hRows (r + 1) v) (hDiff (r + 1) v)
    rw [if_neg (Nat.succ_ne_zero r), add_zero, hEq]
    exact tsum_congr fun d => (hScale (r + 1) v d).trans (Finset.mul_sum ..)
  | zero =>
    let f (d : JetKernelOneStepColorDatum 1) :=
      sourceRGRawColorContraction C 1 d (fun _ => S) (n + 2) α v.val
    have hUnary (d : JetKernelOneStepColorDatum 1) : (∑ a ∈ A 0, row 0 v d a) = f d := by
      have hA : A 0 = {fun _ => true} := by
        ext a
        simp only [A, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
        constructor
        · intro ha
          cases ha₀ : a 0
          · exact (ha (funext fun i => (congrArg a (Fin.eq_zero i)).trans ha₀)).elim
          · exact funext fun i => (congrArg a (Fin.eq_zero i)).trans ha₀
        · rintro rfl h
          exact Bool.noConfusion (congrFun h 0)
      rw [hA, Finset.sum_singleton]
      rfl
    have hsum : Summable f := (hRows 0 v).congr hUnary
    have hSelf : Summable (fun d : JetKernelOneStepCanonicalSelfIndex => f d.datum) :=
      hsum.comp_injective (fun _ _ h => (canonicalSelf_datum_bijective.1 (Subtype.ext h)))
    have hBulk := hWick.rawSelfColours_summable C input hρ hs hζ R (n + 2) α v.val
    rw [h₀] at hBulk
    have hEq := sourcedPlanarSelf_eq_carry_add_of_summable C (n + 2) V.value S α v.val (z v)
      hBulk hSelf (fun d => (hDiff 0 v d.datum).trans (hUnary d.datum))
    simp only [ite_true]
    rw [hEq]
    calc
      (∑' d, scaled 0 v d) = ∑' d, z v * f d := by
        apply tsum_congr
        intro d
        rw [hScale, hUnary]
        simp [cfac]
      _ = z v * (jetKernelOneStepAlternating (S (n + 2)) α v.val +
            ∑' d : JetKernelOneStepCanonicalSelfIndex, f d.datum) := by
        rw [tsum_mul_left]
        exact congrArg (z v * ·)
          (sourcedPlanarUnary_tsum_eq_alternating_carry_add_self_of_summable C S n hn α v.val hsum)
      _ = _ := by
        rw [tsum_mul_left]
        change z v * (_ + ∑' d : JetKernelOneStepCanonicalSelfIndex, f d.datum) =
          z v * S (n + 2) α v.val + z v * (∑' d : JetKernelOneStepCanonicalSelfIndex, f d.datum) + _
        ring

end TiltedIsing.Impl.RG
