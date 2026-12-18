-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRegularFibreSum
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitTorusRooted
import Mathlib.Tactic

/-! # Rooting the short regular UV chart difference -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer Weak51
open scoped ENNReal

private theorem shortAllocation_geometric (m k : ℕ) :
    ((k+1 : ℝ≥0∞)^(m+1) / ((m+1).factorial : ℝ≥0∞)) * (1/4)^k ≤
      3 * (3/4)^k := by
  have h := Real.pow_div_factorial_le_exp (k+1 : ℝ) (by positivity) (m+1)
  have he : Real.exp (k+1 : ℝ) = Real.exp 1 * Real.exp 1 ^ k := by
    rw [add_comm, Real.exp_add, ← Real.exp_nat_mul, mul_one]
  rw [he] at h
  have hb : Real.exp 1 * Real.exp 1 ^ k ≤ 3 * (3 : ℝ)^k :=
    mul_le_mul Real.exp_one_lt_three.le
      (pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le _)
      (pow_nonneg (Real.exp_nonneg _) _) (by norm_num)
  have hr : ((k+1 : ℝ)^(m+1) / (m+1).factorial) * (1/4)^k ≤ 3 * (3/4)^k := by
    calc
      _ ≤ (3 * (3 : ℝ)^k) * (1/4)^k :=
        mul_le_mul_of_nonneg_right (h.trans hb) (by positivity)
      _ = _ := by rw [mul_assoc, ← mul_pow]; norm_num
  have hn := ENNReal.ofReal_le_ofReal hr
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1/4),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3/4)] at hn
  simpa [ENNReal.ofReal_add, ENNReal.ofReal_div_of_pos] using hn

/-- Sum an exact short-lift chart difference from rooted tuple bounds.
The tuple bound includes the receiving degree price, while the common
finite-size factor is independent of the allocation and connected order. -/
theorem physicalT3_uvSmoothChart_shortNorm_le_of_tupleBounds
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) {E : Finset CoefficientRgEdge} {m : ℕ}
    (word : Fin (m+1) → E)
    (activity : TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) → ℝ≥0∞)
    (line : QuotientHexVertex (rgPeriodLattice T.basis) →
      QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (hsymm : ∀ x y, line x y = line y x) {η : ℝ} (hη : 0 < η)
    (G δ : ℝ≥0∞) (hline : ∀ x, (∑' y, line x y) ≤ G)
    (hactivity : ∀ x, (∑' p, if x ∈ torusFirstTreesInputSupport p then
      activity p * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal η) (torusFirstTreesInputSupport p)
      else 0) ≤ δ)
    (hbranch : 4 * (G*δ / ENNReal.ofReal η) ≤ 1/4) (Z : ℝ≥0∞)
    {B : ℝ} (hB : 0 ≤ B) (hBudget : 12 * δ * Z ≤ ENNReal.ofReal B) :
    let I := {i : PhysicalT3UVChartFibre T word // VacuumRegularInputs D i.2.2.1.val}
    let a (i : I) := physicalT3_uvSmoothChartRegularHistory D word i.val i.property
    let short (i : I) := (a i).treeLength hT ((a i).shortestLift hT) < vacuumTreeSystole T / 4
    let C := SourcedJetChart (torusFirstStepModePeriodLattice T)
    ∀ (torus : I → C) (plane : (Σ i : I, (a i).Lifts hT) → C),
      let difference (i : {i : I // short i}) :=
        ‖torus i.val - plane ⟨i.val, (a i.val).shortestLift hT⟩‖
      (∀ k (owner : Fin (m+1) → Fin (k+1))
        (p : {p : Fin (k+1) → TorusFirstTreesInput T
          (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) //
            VacuumTorusAllocationIncident word owner p}),
        (∑' h : {h : UVNativeTupleHistory p.val // ∃ hr : VacuumRegularInputs D p.val,
          short ⟨⟨k,owner,p,h⟩,hr⟩}, ENNReal.ofReal (difference
            ⟨⟨⟨k,owner,p,h.val⟩,h.property.choose⟩,h.property.choose_spec⟩)) ≤
          firstTreePatternTupleWeight torusFirstTreesInputSupport activity line p.val /
            ((k+1).factorial : ℝ≥0∞) / ((m+1).factorial : ℝ≥0∞) * Z) →
      Summable difference ∧ (∑' i, difference i) ≤ B := by
  classical
  intro I a short C torus plane difference hTuple
  let U (k : ℕ) (owner : Fin (m+1) → Fin (k+1)) :=
    {p : Fin (k+1) → TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) //
      VacuumTorusAllocationIncident word owner p}
  let H (k : ℕ) (owner : Fin (m+1) → Fin (k+1)) (p : U k owner) :=
    {h : UVNativeTupleHistory p.val // ∃ hr : VacuumRegularInputs D p.val,
      short ⟨⟨k,owner,p,h⟩,hr⟩}
  let index (k : ℕ) (owner : Fin (m+1) → Fin (k+1)) (p : U k owner) (h : H k owner p) :
      {i : I // short i} :=
    ⟨⟨⟨k,owner,p,h.val⟩,h.property.choose⟩,h.property.choose_spec⟩
  have hOrder (k : ℕ) (owner : Fin (m+1) → Fin (k+1)) :
      (∑' p : U k owner, ∑' h : H k owner p, ENNReal.ofReal (difference (index k owner p h))) ≤
        δ * (1/4)^k / ((m+1).factorial : ℝ≥0∞) * Z := by
    let r (p : U k owner) (h : H k owner p) : ℂ := (difference (index k owner p h) : ℝ)
    have hn (p : U k owner) (h : H k owner p) :
        ‖r p h‖ = difference (index k owner p h) :=
      (Complex.norm_real _).trans (Real.norm_of_nonneg (norm_nonneg _))
    have hb := physicalFieldSplit_torusAllocated_mass_le_of_tupleBounds T word owner
      activity line hsymm hη G δ hline hactivity hbranch Z (H k owner) r
    simp only [ENNReal.tsum_sigma', hn] at hb
    exact hb (hTuple k owner)
  let move (i : {i : I // short i}) : Σ (k : ℕ) (owner : Fin (m+1) → Fin (k+1))
      (p : U k owner), H k owner p :=
    ⟨i.val.val.1,i.val.val.2.1,i.val.val.2.2.1,i.val.val.2.2.2,i.val.property,i.property⟩
  have hleft : Function.LeftInverse (fun j => index j.1 j.2.1 j.2.2.1 j.2.2.2) move := by
    intro i
    rfl
  have hBound : (∑' i, ENNReal.ofReal (difference i)) ≤ 12 * δ * Z := by
    calc
      _ ≤ ∑' (k : ℕ) (owner : Fin (m+1) → Fin (k+1)) (p : U k owner) (h : H k owner p),
          ENNReal.ofReal (difference (index k owner p h)) := by
        simpa only [ENNReal.tsum_sigma', Function.comp_def, hleft] using
          (ENNReal.tsum_comp_le_tsum_of_injective hleft.injective
            (fun j => ENNReal.ofReal (difference (index j.1 j.2.1 j.2.2.1 j.2.2.2))))
      _ ≤ ∑' k : ℕ, ∑ _ : Fin (m+1) → Fin (k+1), δ * (1/4)^k / ((m+1).factorial : ℝ≥0∞) * Z := by
        apply ENNReal.tsum_le_tsum
        intro k
        rw [tsum_fintype]
        exact Finset.sum_le_sum fun owner _ => hOrder k owner
      _ ≤ ∑' k : ℕ, δ * (3 * (3/4)^k) * Z := by
        apply ENNReal.tsum_le_tsum
        intro k
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
        rw [show (k+1 : ℝ≥0∞)^(m+1) * (δ * (1/4)^k / ((m+1).factorial : ℝ≥0∞) * Z) =
          δ * (((k+1 : ℝ≥0∞)^(m+1) / ((m+1).factorial : ℝ≥0∞)) * (1/4)^k) * Z by
            simp only [div_eq_mul_inv]; ac_rfl]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (shortAllocation_geometric m k) bot_le) bot_le
      _ = _ := by
        simp only [← mul_assoc, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
        have he : (1 - (3/4 : ℝ≥0∞))⁻¹ = 4 := by
          rw [show (3/4 : ℝ≥0∞) = ENNReal.ofReal (3/4 : ℝ) by
                rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
                norm_num,
              ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num : (0 : ℝ) ≤ 3/4),
              ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1-3/4)]
          norm_num
        rw [he]
        ring
  have hFinite (F : Finset {i : I // short i}) : (∑ i ∈ F, difference i) ≤ B := by
    apply (ENNReal.ofReal_le_ofReal_iff hB).mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg _)]
    exact (ENNReal.sum_le_tsum F).trans (hBound.trans hBudget)
  exact ⟨summable_of_sum_le (fun _ => norm_nonneg _) hFinite,
    Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) hFinite⟩

end TiltedIsing.Impl.RG.Packet3
