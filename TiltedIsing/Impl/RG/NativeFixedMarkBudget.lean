-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.NativeFieldReadout
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkStepBudget
public import TiltedIsing.Impl.RG.CoefficientRgSourceUltravioletTreeLength
public import TiltedIsing.Impl.RG.CoefficientRgSourceTaylorReadout
import TiltedIsing.Impl.RG.CriticalFlowNativeSourceRestriction
import TiltedIsing.Impl.RG.CriticalFlowNativeRunningShellCaps
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedShellBound
import Mathlib.Tactic

/-! # Aggregate fixed-mark word control from the rooted mass -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Lozenge Packet3 Weak51
open scoped ENNReal NNReal

local instance p188FixedWordOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

namespace Packet8NativeTrajectoryAt

variable {F : Weak51.Family} {β x y : ℝ}
  {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
  {w : LiquidHoneycombWeights} {d : ℝ}

private theorem sqrt_fixedMarkDiameter_le_anchoredTreeLength
    {n m : ℕ} (hn : 0 < n) (α : Fin n → Fin 4) (x : Fin n → Pt)
    (e : Fin m → CoefficientRgEdge) :
    let μ := (↑(List.ofFn e) : Multiset CoefficientRgEdge).toFinsupp
    let S := firstBulkSourceMarkedSupport
      (Finset.univ.image (initialEndpoint_originalTuple α x)) μ
    Real.sqrt (Metric.diam
      (Set.range (fun i => rgIntegerDisplacement (-x i)) ∪
        Set.range (fun j => rgIntegerDisplacement (selectedPatchFourierCoord (e j).1)))) ≤
      anchoredTreeLength S := by
  classical
  intro μ S
  let X := Set.range (fun i => rgIntegerDisplacement (-x i)) ∪
    Set.range (fun j => rgIntegerDisplacement (selectedPatchFourierCoord (e j).1))
  have hfield (i : Fin n) :
      initialEndpoint_originalTuple α x i ∈ S :=
    (mem_firstBulkSourceMarkedSupport _ _ _).mpr
      (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hsource (j : Fin m) :
      firstTreePlanarOccurrence (blackVertex (e j).1) ∈ S := by
    have hμ : μ (e j) ≠ 0 := by
      change ((↑(List.ofFn e) : Multiset CoefficientRgEdge).toFinsupp) (e j) ≠ 0
      rw [← Finsupp.mem_support_iff, Multiset.toFinsupp_support]
      exact Multiset.mem_toFinset.mpr
        (by simpa only [Multiset.mem_coe, List.mem_ofFn] using
          (show ∃ i, e i = e j from ⟨j, rfl⟩))
    exact (mem_firstBulkSourceMarkedSupport _ _ _).mpr
      (Or.inr ⟨e j, hμ, by simp [firstBulkSourceEdgeOccurrences]⟩)
  have hcover (y : ℝ × ℝ) (hy : y ∈ X) :
      ∃ v ∈ S, y = -rgIntegerDisplacement v.2 := by
    rcases hy with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨_, hfield i, by
        ext <;> simp [rgIntegerDisplacement, initialEndpoint_originalTuple]⟩
    · exact ⟨_, hsource j, by
        ext <;> simp [rgIntegerDisplacement, firstTreePlanarOccurrence, blackVertex,
          selectedPatchFourierCoord]⟩
  have hlen : 0 ≤ anchoredTreeLength S := by
    have h := sqrt_sourceOccurrenceSeparation_le_anchoredTreeLength (hfield ⟨0, hn⟩)
      (hfield ⟨0, hn⟩)
    exact (Real.sqrt_nonneg _).trans h
  apply (Real.sqrt_le_left hlen).mpr
  apply Metric.diam_le_of_forall_dist_le (sq_nonneg _)
  intro y hy z hz
  obtain ⟨v, hv, rfl⟩ := hcover y hy
  obtain ⟨u, hu, rfl⟩ := hcover z hz
  let d₁ : ℝ := ((v.2.1 - u.2.1 : ℤ) : ℝ)
  let d₂ : ℝ := ((v.2.2 - u.2.2 : ℤ) : ℝ)
  have hgeom := sqrt_sourceOccurrenceSeparation_le_anchoredTreeLength hv hu
  have hgeom' : Real.sqrt (d₁ ^ 2 + d₂ ^ 2) ≤ anchoredTreeLength S ^ 2 := by
    have hsqrt := (Real.sqrt_le_left hlen).mp hgeom
    simpa [d₁, d₂] using hsqrt
  apply le_trans _ hgeom'
  rw [dist_eq_norm, neg_sub_neg,
    norm_sub_rev (rgIntegerDisplacement u.2) (rgIntegerDisplacement v.2)]
  change max ‖(v.2.1 : ℝ) - (u.2.1 : ℝ)‖ ‖(v.2.2 : ℝ) - (u.2.2 : ℝ)‖ ≤
    Real.sqrt (d₁ ^ 2 + d₂ ^ 2)
  simp only [← Int.cast_sub, Real.norm_eq_abs]
  exact max_le
    ((Real.le_sqrt (abs_nonneg d₁) (by positivity)).mpr
      (by rw [sq_abs]; exact le_add_of_nonneg_right (sq_nonneg d₂)))
    ((Real.le_sqrt (abs_nonneg d₂) (by positivity)).mpr
      (by rw [sq_abs]; exact le_add_of_nonneg_left (sq_nonneg d₁)))

/-- The mass bounds the aggregate fixed-mark field-word row. The
source radius is halved so its edge-order factor can be divided out and
left as a geometric constant for the seed. -/
theorem fixedMarkWordBudget_of_P188Corrected
    (T : Packet8NativeTrajectoryAt hb hx w d)
    {a c K : P188.Pos} {r : ℝ≥0}
    (hP188 : P188.Corrected T a c K r) (hr : 0 < r)
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hρc : ρ ≤ c.val)
    (hs : 0 < s) (hs₁ : s ≤ 1) (hscale : 2 * κ * Real.sqrt s ≤ a.val) :
    ∀ {m : ℕ}, m ≠ 0 → ∀ (e : Fin m → CoefficientRgEdge),
      let row (z : SourceRGFixedMarkWord) :=
        sourceRGFixedMarkWordWeight (2 * κ) ρ s e z *
          ‖coefficientRgSourceTupleReadout
            (fun E A => T.sourceField A z.1.val (fun i => (z.2 i).1) (fun i => (z.2 i).2)) e‖
      Summable row ∧ (∑' z, row z) ≤
        max 1 (K.val * (d + (r / 2 : ℝ))) * ((r / 2 : ℝ)⁻¹) ^ m := by
  classical
  intro m hm e row
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  let r₀ : ℝ≥0 := r / 2
  have hr₀ : 0 < r₀ := by dsimp [r₀]; exact half_pos hr
  have hr₀r : r₀ ≤ r := by
    dsimp [r₀]
    have hrr : (0 : ℝ) ≤ (r : ℝ) := by positivity
    exact_mod_cast (half_le_self hrr)
  let root := firstTreePlanarOccurrence (blackVertex (e ⟨0, hmpos⟩).1)
  let Index := Σ n : ℕ, Σ k : ℕ,
    (Fin n → JetLeg × Pt) × (Fin k → CoefficientRgEdge)
  let massTerm (i : Index) : ℝ≥0∞ :=
    let S := firstBulkSourceMarkedSupport
      (Finset.univ.image
        (initialEndpoint_originalTuple (fun j => (i.2.2.1 j).1.1)
          (fun j => -(i.2.2.1 j).2))) (P188.counts i.2.2.2)
    let v := if i.1 = 0 then P188.uv T i.2.2.2 else
      T.correctedSource (List.ofFn i.2.2.2) i.1
        (fun j => (i.2.2.1 j).1) (fun j => (i.2.2.1 j).2)
    if root ∈ S then ENNReal.ofReal
      (‖v‖ * c.val ^ i.1 / i.1.factorial * (r₀ : ℝ) ^ i.2.1 *
        Real.exp (a.val * anchoredTreeLength S)) else 0
  let inject (z : SourceRGFixedMarkWord) : Index := ⟨z.1.val, ⟨m, (z.2, e)⟩⟩
  have hinject : Function.Injective inject := by
    rintro ⟨n, z⟩ ⟨n', z'⟩ h
    change (⟨n.val, ⟨m, (z, e)⟩⟩ : Index) = ⟨n'.val, ⟨m, (z', e)⟩⟩ at h
    obtain ⟨hval, htail⟩ := Sigma.mk.inj_iff.mp h
    have hn' : n = n' := Subtype.ext hval
    subst n'
    have hz : z = z' := by
      have htailEq :
          (⟨m, (z, e)⟩ : Σ k : ℕ, (Fin n.val → JetLeg × Pt) ×
            (Fin k → CoefficientRgEdge)) = ⟨m, (z', e)⟩ := by
        simpa only [heq_eq_eq] using htail
      have hpair := (Sigma.mk.inj_iff.mp htailEq).2
      have hpairEq : (z, e) = (z', e) := by simpa only [heq_eq_eq] using hpair
      exact congrArg Prod.fst hpairEq
    subst z'
    rfl
  have hroot (n : ℕ) (z : Fin n → JetLeg × Pt) :
      root ∈ firstBulkSourceMarkedSupport
        (Finset.univ.image
          (initialEndpoint_originalTuple (fun i => (z i).1.1) (fun i => -(z i).2)))
        (P188.counts e) := by
    apply (mem_firstBulkSourceMarkedSupport _ _ _).mpr
    right
    have he : (P188.counts e) (e ⟨0, hmpos⟩) ≠ 0 := by
      change ((↑(List.ofFn e) : Multiset CoefficientRgEdge).toFinsupp)
        (e ⟨0, hmpos⟩) ≠ 0
      rw [← Finsupp.mem_support_iff, Multiset.toFinsupp_support]
      apply Multiset.mem_toFinset.mpr
      simpa only [Multiset.mem_coe, List.mem_ofFn] using
        (show ∃ i, e i = e ⟨0, hmpos⟩ from ⟨⟨0, hmpos⟩, rfl⟩)
    exact ⟨e ⟨0, hmpos⟩, he, by simp [firstBulkSourceEdgeOccurrences, root]⟩
  have hrootMass : (∑' i : Index, massTerm i) ≤
      ENNReal.ofReal (max 1 (K.val * (d + (r₀ : ℝ)))) := by
    have hRoot :
        (∑' i : Index, massTerm i) ≤ P188.mass T a c r₀ := by
      unfold P188.mass
      apply le_iSup_of_le root
      calc
        (∑' i : Index, massTerm i) =
            ∑' n : ℕ, ∑' j : Σ k : ℕ,
              (Fin n → JetLeg × Pt) × (Fin k → CoefficientRgEdge), massTerm ⟨n, j⟩ :=
          ENNReal.tsum_sigma' _
        _ = ∑' n : ℕ, ∑' k : ℕ,
            ∑' p : (Fin n → JetLeg × Pt) × (Fin k → CoefficientRgEdge),
              massTerm ⟨n, ⟨k, p⟩⟩ := by
          apply tsum_congr
          intro n
          exact ENNReal.tsum_sigma' _
        _ = ∑' n : ℕ, ∑' k : ℕ,
            ∑' z : Fin n → JetLeg × Pt, ∑' f : Fin k → CoefficientRgEdge,
              massTerm ⟨n, ⟨k, (z, f)⟩⟩ := by
          apply tsum_congr
          intro n
          apply tsum_congr
          intro k
          exact ENNReal.tsum_prod'
        _ ≤ _ := by simp [massTerm]
    have hmass := hP188.1 r₀ hr₀r
    exact hRoot.trans (hmass.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
  have hpoint (z : SourceRGFixedMarkWord) :
      ENNReal.ofReal ((r₀ : ℝ) ^ m * row z) ≤ massTerm (inject z) := by
    let n := z.1.val
    have hn : 0 < n := lt_of_lt_of_le (by norm_num) z.1.property
    let α := fun i => (z.2 i).1
    let x := fun i => (z.2 i).2
    let S := firstBulkSourceMarkedSupport
      (Finset.univ.image (initialEndpoint_originalTuple (fun i => (α i).1) (fun i => -x i)))
      (P188.counts e)
    have hmem : root ∈ S := by
      simpa [root, S, α, x] using hroot n z.2
    have hreadout : coefficientRgSourceTupleReadout
        (fun E A => T.sourceField A n α x) e = T.correctedSource (List.ofFn e) n α x :=
      T.sourceField_tupleReadout_eq_correctedSource hP188 hr hmpos e
        hn α x
    have hgeom : Real.sqrt (Metric.diam
        (Set.range (fun i => rgIntegerDisplacement (x i)) ∪
          Set.range (fun j => rgIntegerDisplacement (selectedPatchFourierCoord (e j).1)))) ≤
        anchoredTreeLength S := by
      simpa [S, P188.counts] using
        sqrt_fixedMarkDiameter_le_anchoredTreeLength
          (n := n) hn
          (fun i => (α i).1) (fun i => -x i) e
    have hlen : 0 ≤ anchoredTreeLength S := by
      have h := sqrt_sourceOccurrenceSeparation_le_anchoredTreeLength hmem hmem
      exact (Real.sqrt_nonneg _).trans h
    have hExp : sourceRGFixedMarkOutgoingWeight (2 * κ) s x e ≤
        Real.exp (a.val * anchoredTreeLength S) := by
      unfold sourceRGFixedMarkOutgoingWeight
      have hd : 0 ≤ Metric.diam
          (Set.range (fun i => rgIntegerDisplacement (x i)) ∪
            Set.range (fun j => rgIntegerDisplacement (selectedPatchFourierCoord (e j).1))) :=
        Metric.diam_nonneg
      have hsqrt : Real.sqrt (s * Metric.diam
          (Set.range (fun i => rgIntegerDisplacement (x i)) ∪
            Set.range (fun j => rgIntegerDisplacement (selectedPatchFourierCoord (e j).1)))) =
          Real.sqrt s * Real.sqrt (Metric.diam
            (Set.range (fun i => rgIntegerDisplacement (x i)) ∪
              Set.range (fun j => rgIntegerDisplacement (selectedPatchFourierCoord (e j).1)))) :=
        Real.sqrt_mul hs.le _
      apply Real.exp_le_exp.mpr
      rw [hsqrt]
      have hdiam := hgeom
      have hκs : 0 ≤ 2 * κ * Real.sqrt s := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
      calc
        2 * κ * (Real.sqrt s * Real.sqrt (Metric.diam _)) ≤
            2 * κ * Real.sqrt s * anchoredTreeLength S := by
          convert mul_le_mul_of_nonneg_left hdiam hκs using 1 <;> ring
        _ ≤ a.val * anchoredTreeLength S :=
          mul_le_mul_of_nonneg_right hscale hlen
    have hpow1exp : (0 : ℝ) ≤ (n : ℝ) / 2 - 1 := by
      have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast z.1.property
      linarith
    have hpow1 : s ^ ((n : ℝ) / 2 - 1) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_ge hs hs₁ hpow1exp).trans_eq (Real.rpow_zero s)
    have hpow2 : s ^ jetWordOrder α ≤ 1 := pow_le_one₀ hs.le hs₁
    have hρpow : ρ ^ n ≤ c.val ^ n := pow_le_pow_left₀ hρ.le hρc n
    have hweight : ρ ^ n *
          (s ^ ((n : ℝ) / 2 - 1) * (s ^ jetWordOrder α *
            sourceRGFixedMarkOutgoingWeight (2 * κ) s x e)) ≤
        c.val ^ n * Real.exp (a.val * anchoredTreeLength S) := by
      have hjet : s ^ jetWordOrder α *
          sourceRGFixedMarkOutgoingWeight (2 * κ) s x e ≤
          sourceRGFixedMarkOutgoingWeight (2 * κ) s x e := by
        unfold sourceRGFixedMarkOutgoingWeight
        calc
          _ ≤ 1 * Real.exp _ := mul_le_mul_of_nonneg_right hpow2 (Real.exp_nonneg _)
          _ = _ := by ring
      have hscales : s ^ ((n : ℝ) / 2 - 1) *
          (s ^ jetWordOrder α * sourceRGFixedMarkOutgoingWeight (2 * κ) s x e) ≤
          sourceRGFixedMarkOutgoingWeight (2 * κ) s x e := by
        unfold sourceRGFixedMarkOutgoingWeight at hjet ⊢
        calc
          _ ≤ s ^ ((n : ℝ) / 2 - 1) *
              Real.exp _ :=
            mul_le_mul_of_nonneg_left hjet (Real.rpow_nonneg hs.le _)
          _ ≤ 1 * Real.exp _ := mul_le_mul_of_nonneg_right hpow1 (Real.exp_nonneg _)
          _ = _ := by ring
      calc
        _ ≤ ρ ^ n * sourceRGFixedMarkOutgoingWeight (2 * κ) s x e :=
          mul_le_mul_of_nonneg_left hscales (pow_nonneg hρ.le _)
        _ ≤ ρ ^ n * Real.exp (a.val * anchoredTreeLength S) := by
          exact mul_le_mul_of_nonneg_left hExp (pow_nonneg hρ.le _)
        _ ≤ c.val ^ n * Real.exp (a.val * anchoredTreeLength S) :=
          mul_le_mul_of_nonneg_right hρpow (Real.exp_nonneg _)
    have hrowReal : (r₀ : ℝ) ^ m * row z ≤
        ‖coefficientRgSourceTupleReadout
          (fun E A => T.sourceField A n α (fun i => x i)) e‖ *
          c.val ^ n / n.factorial * (r₀ : ℝ) ^ m *
            Real.exp (a.val * anchoredTreeLength S) := by
      have hcoeff : 0 ≤ ‖coefficientRgSourceTupleReadout
          (fun E A => T.sourceField A n α (fun i => x i)) e‖ := norm_nonneg _
      have hfac : 0 ≤ (n.factorial : ℝ)⁻¹ := by positivity
      dsimp [row, sourceRGFixedMarkWordWeight]
      dsimp only [n, α, x]
      rw [div_eq_mul_inv]
      calc
        _ = (r₀ : ℝ) ^ m * (ρ ^ n *
            (s ^ ((n : ℝ) / 2 - 1) *
              (s ^ jetWordOrder α * sourceRGFixedMarkOutgoingWeight (2 * κ) s x e)) *
              (n.factorial : ℝ)⁻¹) *
            ‖coefficientRgSourceTupleReadout
              (fun E A => T.sourceField A n α (fun i => x i)) e‖ := by ring
        _ ≤ (r₀ : ℝ) ^ m *
            (c.val ^ n * Real.exp (a.val * anchoredTreeLength S) *
              (n.factorial : ℝ)⁻¹) *
            ‖coefficientRgSourceTupleReadout
              (fun E A => T.sourceField A n α (fun i => x i)) e‖ := by
          gcongr
        _ = _ := by ring
    have hrow := ENNReal.ofReal_le_ofReal hrowReal
    have hmassTerm : massTerm (inject z) = ENNReal.ofReal
        (‖T.correctedSource (List.ofFn e) n α x‖ *
          c.val ^ n / n.factorial * (r₀ : ℝ) ^ m *
            Real.exp (a.val * anchoredTreeLength S)) := by
      simp [massTerm, inject, n, α, x, S, hmem, Nat.ne_of_gt hn]
    rw [hreadout] at hrow
    rw [hmassTerm]
    exact hrow
  have hsum : (∑' z, ENNReal.ofReal ((r₀ : ℝ) ^ m * row z)) ≤
      ENNReal.ofReal (max 1 (K.val * (d + (r₀ : ℝ)))) := by
    calc
      _ ≤ ∑' z, massTerm (inject z) := ENNReal.tsum_le_tsum hpoint
      _ ≤ ∑' i : Index, massTerm i :=
        ENNReal.tsum_comp_le_tsum_of_injective hinject massTerm
      _ ≤ _ := hrootMass
  have hfinite : (∑' z, ENNReal.ofReal ((r₀ : ℝ) ^ m * row z)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum
  have hrowNonneg (z : SourceRGFixedMarkWord) : 0 ≤ row z := by
    dsimp [row, sourceRGFixedMarkWordWeight, sourceRGFixedMarkOutgoingWeight]
    positivity
  have hscaledNonneg (z : SourceRGFixedMarkWord) :
      0 ≤ (r₀ : ℝ) ^ m * row z :=
    mul_nonneg (pow_nonneg (by exact_mod_cast hr₀.le) _) (hrowNonneg z)
  have hscaled : Summable (fun z => (r₀ : ℝ) ^ m * row z) := by
    exact (ENNReal.summable_toReal hfinite).congr (fun z =>
      ENNReal.toReal_ofReal (hscaledNonneg z))
  have hrowSum : Summable row :=
    (summable_mul_left_iff (pow_pos (by exact_mod_cast hr₀) m).ne').mp hscaled
  have hbound : (∑' z, (r₀ : ℝ) ^ m * row z) ≤
      max 1 (K.val * (d + (r₀ : ℝ))) := by
    have hsumReal : ENNReal.ofReal (∑' z, (r₀ : ℝ) ^ m * row z) =
        ∑' z, ENNReal.ofReal ((r₀ : ℝ) ^ m * row z) :=
      ENNReal.ofReal_tsum_of_nonneg
        hscaledNonneg hscaled
    have hsumOfReal : ENNReal.ofReal (∑' z, (r₀ : ℝ) ^ m * row z) ≤
        ENNReal.ofReal (max 1 (K.val * (d + (r₀ : ℝ)))) := by
      rw [hsumReal]
      exact hsum
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsumOfReal
  have hfactor : 0 < (r₀ : ℝ) ^ m := pow_pos (by exact_mod_cast hr₀) _
  have hscaledBound : (r₀ : ℝ) ^ m * (∑' z, row z) ≤
      max 1 (K.val * (d + (r₀ : ℝ))) := by
    simpa only [tsum_mul_left] using hbound
  have hresult : (∑' z, row z) ≤
      max 1 (K.val * (d + (r₀ : ℝ))) * ((r₀ : ℝ)⁻¹) ^ m := by
    have hmulBound : (∑' z, row z) * (r₀ : ℝ) ^ m ≤
        max 1 (K.val * (d + (r₀ : ℝ))) := by
      rw [mul_comm]
      exact hscaledBound
    calc
      ∑' z, row z =
          ((∑' z, row z) * (r₀ : ℝ) ^ m) * ((r₀ : ℝ) ^ m)⁻¹ := by
            field_simp [ne_of_gt hfactor]
      _ ≤ max 1 (K.val * (d + (r₀ : ℝ))) * ((r₀ : ℝ) ^ m)⁻¹ :=
        mul_le_mul_of_nonneg_right hmulBound (inv_nonneg.mpr hfactor.le)
      _ = max 1 (K.val * (d + (r₀ : ℝ))) * ((r₀ : ℝ)⁻¹) ^ m := by rw [inv_pow]
  exact ⟨hrowSum, hresult⟩

private theorem sourceTupleReadout_eq_taylorReadout_of_powerSeries
    (G : (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → ℂ)
    {E : Finset CoefficientRgEdge} {p : FormalMultilinearSeries ℂ
      (CoefficientRgFiniteSource E) ℂ} {r : ℝ≥0∞}
    (hG : HasFPowerSeriesOnBall (𝕜 := ℂ) (G E) p 0 r)
    (hcompat : ∀ {F} (_ : F ⊆ E) (A : CoefficientRgFiniteSource F),
      G F A = G E (coefficientRgSourceExtendTo F E A))
    {m : ℕ} (e : Fin m → E) :
    coefficientRgSourceTupleReadout G (Subtype.val ∘ e) =
      coefficientRgSourceTaylorReadout (G E) e := by
  let S := coefficientRgSourceTupleSupport (Subtype.val ∘ e)
  have hSE : S ⊆ E := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact (e i).property
  let e₀ (i : Fin m) : S :=
    ⟨(e i).val, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  exact coefficientRgSourceTaylorReadout_eq_of_extension
    (coefficientRgSourceExtendTo S E) Metric.isOpen_eball
    (Metric.mem_eball_self hG.r_pos) hG.analyticOnNhd.contDiffOn_of_completeSpace
    (Filter.Eventually.of_forall (hcompat hSE)) e₀ e
    (fun i => coefficientRgSourceExtendTo_single hSE (e₀ i))

/-- The rooted mass controls the TaylorReadout word clause
on each finite support, provided the native field has its stated germ.
The tuple-to-Taylor adapter uses extension by zero, so the support of the
readout is the actual tuple support. -/
theorem fixedMarkTaylorWordBudget_of_P188Corrected
    (T : Packet8NativeTrajectoryAt hb hx w d)
    {a c K : P188.Pos} {r : ℝ≥0}
    (hP188 : P188.Corrected T a c K r) (hr : 0 < r)
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hρc : ρ ≤ c.val)
    (hs : 0 < s) (hs₁ : s ≤ 1) (hscale : 2 * κ * Real.sqrt s ≤ a.val)
    (hAnalytic : ∀ (E : Finset CoefficientRgEdge) n α x, ∃ p,
      HasFPowerSeriesOnBall (𝕜 := ℂ)
        (fun A : CoefficientRgFiniteSource E => T.sourceField A n α x) p 0
        (ENNReal.ofReal (r : ℝ))) :
    ∀ (b : Bool) {m : ℕ}, m ≠ 0 → ∀ (E : Finset CoefficientRgEdge)
      (e : Fin m → E),
      let κ' := if b then 2 * κ else κ
      let row (z : SourceRGFixedMarkWord) :=
        sourceRGFixedMarkWordWeight κ' ρ s (Subtype.val ∘ e) z *
          ‖coefficientRgSourceTaylorReadout
            (fun A => T.sourceField A z.1.val (fun i => (z.2 i).1)
              (fun i => (z.2 i).2)) e‖
      Summable row ∧ (∑' z, row z) ≤
        max 1 (K.val * (d + (r / 2 : ℝ))) * ((r / 2 : ℝ)⁻¹) ^ m := by
  classical
  intro b m hm E e
  let κ₀ := if b then κ else κ / 2
  have hκ₀ : 0 ≤ κ₀ := by
    dsimp [κ₀]
    split_ifs <;> positivity
  have hscale₀ : 2 * κ₀ * Real.sqrt s ≤ a.val := by
    by_cases hb : b
    · simpa [κ₀, hb] using hscale
    · have hhalf : κ * Real.sqrt s ≤ 2 * κ * Real.sqrt s := by
        nlinarith [mul_nonneg hκ (Real.sqrt_nonneg s)]
      have heq : 2 * (κ / 2) * Real.sqrt s = κ * Real.sqrt s := by ring
      have hκ₀eq : κ₀ = κ / 2 := by simp [κ₀, hb]
      rw [hκ₀eq, heq]
      exact hhalf.trans hscale
  have hBudget := T.fixedMarkWordBudget_of_P188Corrected hP188 hr hκ₀ hρ hρc
    hs hs₁ hscale₀ hm (Subtype.val ∘ e)
  have hread (z : SourceRGFixedMarkWord) :
      coefficientRgSourceTupleReadout
        (fun F A => T.sourceField A z.1.val (fun i => (z.2 i).1) (fun i => (z.2 i).2))
        (Subtype.val ∘ e) =
      coefficientRgSourceTaylorReadout
        (fun A => T.sourceField A z.1.val (fun i => (z.2 i).1) (fun i => (z.2 i).2)) e := by
    obtain ⟨p, hp⟩ := hAnalytic E z.1.val (fun i => (z.2 i).1) (fun i => (z.2 i).2)
    exact sourceTupleReadout_eq_taylorReadout_of_powerSeries
      (fun (F : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource F) =>
        T.sourceField A z.1.val (fun i => (z.2 i).1) (fun i => (z.2 i).2))
      hp (fun {F : Finset CoefficientRgEdge} (hFE : F ⊆ E)
          (A : CoefficientRgFiniteSource F) => by
        have h := congrFun (congrFun (congrFun (T.sourceField_extend hFE A) z.1.val)
          (fun i => (z.2 i).1)) (fun i => (z.2 i).2)
        change T.sourceField A z.1.val (fun i => (z.2 i).1) (fun i => (z.2 i).2) =
          T.sourceField (coefficientRgSourceExtendTo F E A) z.1.val
            (fun i => (z.2 i).1) (fun i => (z.2 i).2)
        have hargs : coefficientRgSourceExtend hFE A = coefficientRgSourceExtendTo F E A := by
          ext f
          by_cases hf : (f : CoefficientRgEdge) ∈ F
          · simp [coefficientRgSourceExtend, coefficientRgSourceExtendTo, hf, hFE hf]
          · simp [coefficientRgSourceExtend, coefficientRgSourceExtendTo, hf]
        rw [← hargs]
        exact h.symm) e
  have hWeight : (if b then 2 * κ else κ) = 2 * κ₀ := by
    by_cases hb : b <;> simp [κ₀, hb] <;> ring
  have hrowEq : (fun z => sourceRGFixedMarkWordWeight (2 * κ₀) ρ s
      (Subtype.val ∘ e) z *
      ‖coefficientRgSourceTupleReadout
        (fun F A => T.sourceField A z.1.val (fun i => (z.2 i).1) (fun i => (z.2 i).2))
        (Subtype.val ∘ e)‖) = fun z =>
      sourceRGFixedMarkWordWeight (if b then 2 * κ else κ) ρ s
        (Subtype.val ∘ e) z *
      ‖coefficientRgSourceTaylorReadout
        (fun A => T.sourceField A z.1.val (fun i => (z.2 i).1) (fun i => (z.2 i).2)) e‖ := by
    funext z
    rw [← hWeight, hread z]
  have hrowPointwise (z : SourceRGFixedMarkWord) := congrFun hrowEq z
  rcases hBudget with ⟨hSum, hBound⟩
  change Summable (fun z => sourceRGFixedMarkWordWeight (if b then 2 * κ else κ) ρ s
      (Subtype.val ∘ e) z *
      ‖coefficientRgSourceTaylorReadout
        (fun A => T.sourceField A z.1.val (fun i => (z.2 i).1) (fun i => (z.2 i).2)) e‖) ∧
    (∑' z, sourceRGFixedMarkWordWeight (if b then 2 * κ else κ) ρ s
      (Subtype.val ∘ e) z *
      ‖coefficientRgSourceTaylorReadout
        (fun A => T.sourceField A z.1.val (fun i => (z.2 i).1) (fun i => (z.2 i).2)) e‖) ≤ _
  refine ⟨hSum.congr hrowPointwise, ?_⟩
  calc
    _ = ∑' z, sourceRGFixedMarkWordWeight (2 * κ₀) ρ s (Subtype.val ∘ e) z *
        ‖coefficientRgSourceTupleReadout
          (fun F A => T.sourceField A z.1.val (fun i => (z.2 i).1) (fun i => (z.2 i).2))
          (Subtype.val ∘ e)‖ := tsum_congr (fun z => (hrowPointwise z).symm)
    _ ≤ max 1 (K.val * (d + (r / 2 : ℝ))) * ((r / 2 : ℝ)⁻¹) ^ m := hBound

/-- The sampled shell-statement norm cap at a larger spatial weight yields the
two-rate source-free clause used by the running induction. -/
theorem sourceFreeInput_hU_of_largerSpatialWeight
    (T : Packet8NativeTrajectoryAt hb hx w d)
    {κ κcap ρ u : ℝ} (hκ : 0 ≤ κ) (hκcap : 2 * κ ≤ κcap) (hu : 0 ≤ u)
    (hCap : ∀ j, (sourceRGSourceFreeInput T.native T.shells T.prescription
      T.compensated j).normAt κcap ρ (infraredScale T.native.shell j) ≤ ENNReal.ofReal u) :
    ∀ (b : Bool) j,
      let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
      U.FiniteAt (if b then 2 * κ else κ) ρ (infraredScale T.native.shell j) ∧
        (U.normAt (if b then 2 * κ else κ) ρ (infraredScale T.native.shell j)).toReal ≤ u := by
  intro b j
  let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
  have hrate : (if b then 2 * κ else κ) ≤ κcap := by
    by_cases hb : b <;> simp [hb] <;> linarith
  have hnorm : U.normAt (if b then 2 * κ else κ) ρ
      (infraredScale T.native.shell j) ≤ ENNReal.ofReal u :=
    (U.normAt_le_of_spatialWeight_le
      (div_pos T.native.shell.dStar.property (by positivity)).le hrate).trans (hCap j)
  refine ⟨hnorm.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm).trans_eq
    (ENNReal.toReal_ofReal hu)

/-- The sampled support-bound shell producer already contains both the
scale-resolved tree control and the exact line-weight pointwise estimate
required as `G` and `hpoint` in the response theorem. -/
theorem runningShellControl_and_hpoint_of_supportBound
    (support : ℝ) (hsupport : 0 < support) :
    ∃ cap η κ Cint Cgram Cpoint : ℝ,
      0 < cap ∧ 0 < η ∧ 0 < κ ∧ 0 < Cint ∧ 0 < Cgram ∧ 0 < Cpoint ∧
      ∀ {F : Weak51.Family} {β x y : ℝ}
        {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
        {w : LiquidHoneycombWeights} {d : ℝ}
        (T : Packet8NativeTrajectoryAt hb hx w d), T.support = support →
        T.scale.val ≤ cap → (∀ k, |T.normalization.z k| ≤ η) →
      (∀ (b : Bool) j,
        Nonempty (JetKernelTreeShellControl (sourceRGPairing T.native T.shells j)
          (if b then 2 * κ else κ) (infraredScale T.native.shell j) Cint Cgram)) ∧
      (∀ (b : Bool) j (l z : JetLeg × (ℤ × ℤ)),
        ‖(sourceRGPairing T.native T.shells j).value l z‖ *
          jetKernelOneStepLineWeight (if b then 2 * κ else κ)
            (infraredScale T.native.shell j) (l.2 - z.2) ≤
          Cpoint * (infraredScale T.native.shell j) ^
            (1 + (l.1.2.order + z.1.2.order))) := by
  obtain ⟨cap, η, κ, Cint, Cgram, Cpoint, hcap, hη, hκ, hCi, hCg, hCp, hCaps⟩ :=
    Packet8NativeTrajectoryAt.runningShellCaps_of_supportBound support hsupport
  refine ⟨cap, η, κ, Cint, Cgram, Cpoint, hcap, hη, hκ, hCi, hCg, hCp, ?_⟩
  intro F β x y hb hx w d T hSupport hScale hScalar
  constructor
  · intro b j
    have h := hCaps T hSupport hScale hScalar b j
    exact h.1.1.2
  · intro b j l z
    have h := hCaps T hSupport hScale hScalar b j
    exact h.2 l z

end Packet8NativeTrajectoryAt

end TiltedIsing.Impl.RG

end
