-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourcePivotSummation
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedHistorySignedMass
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedHistoryRootReserve
import Mathlib.Tactic

/-! # Physical mass of the sampled Wick subtraction -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- The one-retained sampling term at source zero is summable over the
full occurrence positions, the sampling site and the Wick histories. The
marked input pays the displacement by its spatial reserve. Ordinary inputs
use pinned masses and the physical output has precisely one inverse-area
factor (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRetainedHistories_physicalSampleMass_of_rows
    (D : AdaptedInfraredCutoffData) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧
      ∀ (j : ℕ) {κ c₁ κGram sGram cGram cΓ : ℝ}
        {g : JetKernelOneStepPairingData D.shell.p},
        let s := infraredScale D.shell j
        SourceRGTreeRowControl g κ s c₁ →
        JetKernelTreeShellControl g κGram sGram cGram cΓ →
        κ ≤ κ₀ → sGram ≤ 1 →
        ∀ {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
        (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
        (contracted : Fin (q + q + n)) (slot : Fin n),
        a.owner contracted = root → a.owner (sourceRetainedBlock q n slot) = root →
        ∀ {b : ℝ}, 0 < b →
        ∀ (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
          (Fin (a.words i).length → ℤ × ℤ) → ℂ),
        (∀ i, i ≠ root → ∀ α x t, ‖K i α (fun f => x f + t)‖ = ‖K i α x‖) →
        ∀ (N : Fin (r + 1) → ℝ),
        let coeff (i : Fin (r + 1)) (y : Fin (a.words i).length → JetLeg × (ℤ × ℤ)) :=
          (((s ^ 2)⁻¹ : ℝ) : ℂ) * K i (fun f => (y f).1) (fun f => (y f).2)
        let Y (i : Fin (r + 1)) := {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
          (y (pivot i)).2 = 0}
        let ordinary (i : Fin (r + 1)) (y : Y i) :=
          ‖coeff i y.val‖ * jetPositionWeight κ s (fun f => (y.val f).2)
        (∀ i, i ≠ root → Summable (ordinary i) ∧ (∑' y, ordinary i y) ≤ N i) →
        let κ' := κ + b * Real.sqrt (Real.sqrt 2)
        let marked (y : Fin (a.words root).length → JetLeg × (ℤ × ℤ)) :=
          ‖coeff root y‖ * jetPositionWeight κ' s (Fin.cons (0 : ℤ × ℤ) (fun f => (y f).2))
        Summable marked →
        let H := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
        let cutoff (x : ℤ × ℤ) :=
          shellInverseFourierInterpolation (jetAdaptedExternalCutoff D j) (rgIntegerDisplacement x)
        let F (u : (((Fin (q + q + n) → JetLeg × (ℤ × ℤ)) × (ℤ × ℤ)) × H)) :=
          let sample := sourceRGRetainedHistorySample g a u.2 cutoff κ s
            u.1.1 contracted slot 0 u.1.2
          (s ^ 2)⁻¹ * sample.1 * ‖sample.2‖ * ‖jetKernelOneStepInputProduct a K u.1.1‖
        Summable F ∧
          (∑' u, F u) ≤
            ((Nat.card (JetKernelOneStepAssignedWickTrees
              (fun v => Nat.card {f : Fin q ⊕ Fin q //
                Sum.elim a.blackVertex a.whiteVertex f = v})) : ℝ) *
              ((cΓ * sGram) ^ (q - r) *
                (C * (2 / b ^ 2) * (∏ i ∈ Finset.univ.erase root, N i) * (c₁ * s) ^ r))) *
            ∑' y, marked y := by
  classical
  obtain ⟨C, κ₀, hC, hκ₀, hsample⟩ := sourceRGRetainedHistories_signedSampleMass_of_rows_and_moment D
  refine ⟨C, κ₀, hC, hκ₀, ?_⟩
  intro j κ c₁ κGram sGram cGram cΓ g s T S hκ hsGram r q n a root pivot contracted slot
    hcontracted hslot b hb K hK N coeff Y ordinary hOrd κ' marked hMarked H cutoff F
  let X := {x : Fin (r + 1) → ℤ × ℤ // x root = 0}
  let U := ((((i : Fin (r + 1)) → Y i) × X) × (ℤ × ℤ)) × H
  let e := sourceRGMarkedPivotSiteEquiv (H := H) a root pivot
  let count : ℝ := Nat.card (JetKernelOneStepAssignedWickTrees
    (fun v => Nat.card {f : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex f = v}))
  let B := count * ((cΓ * sGram) ^ (q - r) *
    (C * (2 / b ^ 2) * (∏ i ∈ Finset.univ.erase root, N i) * (c₁ * s) ^ r))
  let massAt (t : ℤ × ℤ) (y : Y root) :=
    ‖coeff root (configTranslate y.val t)‖ *
      jetPositionWeight κ' s (Fin.cons (-t) (fun f => (y.val f).2))
  have hnorm (i : Fin (r + 1)) (y : Fin (a.words i).length → JetLeg × (ℤ × ℤ)) :
      ‖coeff i y‖ = (s ^ 2)⁻¹ * ‖K i (fun f => (y f).1) (fun f => (y f).2)‖ := by
    simp only [coeff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg s))]
  let kernel (y : Fin (a.words root).length → JetLeg × (ℤ × ℤ)) :=
    ‖K root (fun f => (y f).1) (fun f => (y f).2)‖
  have hMass : Summable (fun y => (s ^ 2)⁻¹ * kernel y *
      jetPositionWeight κ' s (Fin.cons (0 : ℤ × ℤ) (fun f => (y f).2))) := by
    simpa only [marked, hnorm] using hMarked
  obtain ⟨hAt, _, _⟩ := sourceRGCenteredPivotMass_of_markedMass (pivot root) κ' s
    (fun y => (s ^ 2)⁻¹ * kernel y) (by simpa only [mul_comm] using hMass)
  have hfiber (t : ℤ × ℤ) :
      Summable (fun u : U => F (e (t, u))) ∧
        (∑' u : U, F (e (t, u))) ≤ B * ∑' y, massAt t y := by
    let E (i : Fin (r + 1)) (y : Y i) :=
      coeff i (configTranslate y.val (if i = root then t else 0))
    let Nt (i : Fin (r + 1)) := if i = root then (2 / b ^ 2) * ∑' y, massAt t y else N i
    let picked := Fin.cast (congrArg (fun i => (a.words i).length) hslot)
      (a.wordSlot (sourceRetainedBlock q n slot))
    let charge (y : Y root) := s * ‖rgIntegerDisplacement ((y.val picked).2 - (-t))‖
    have ht : Summable (massAt t) := by
      simpa only [massAt, hnorm, kernel, configTranslate, mul_comm] using hAt t
    have hmom := sourceRGRetainedHistory_sampleMoment_of_rootMass
      (fun y : Y root => fun f => (y.val f).2) picked (-t) κ T.scale_pos hb (M := ∑' y, massAt t y) (E root)
    have hAtEq (y : Y root) : ‖E root y‖ * jetPositionWeight κ' s
        (Fin.cons (-t) (fun f => (y.val f).2)) = massAt t y := by
      simp [E, massAt]
    have hroot := hmom
      (ht.congr fun y => (hAtEq y).symm)
      (le_of_eq (tsum_congr hAtEq))
    have hInputs (i : Fin (r + 1)) :
        let A (y : Y i) := if hi : i = root then
          (‖E i y‖ * jetPositionWeight κ s (Fin.cons (-t) (fun f => (y.val f).2))) *
            charge (hi ▸ y)
          else ‖E i y‖ * jetPositionWeight κ s (fun f => (y.val f).2)
        Summable A ∧ (∑' y, A y) ≤ Nt i := by
      by_cases hi : i = root
      · subst i
        simpa only [charge, Nt, dite_eq_left rfl, dite_true, ite_true] using hroot
      · have hzero (y : Y i) : configTranslate y.val (0 : ℤ × ℤ) = y.val := by
          funext f
          simp [configTranslate]
        simpa only [dite_eq_right hi, Nt, ite_eq_right hi, E, hzero, ordinary] using hOrd i hi
    have hLocal := hsample j T S hκ hsGram a root pivot contracted (-t) slot hcontracted hslot
      E Nt (fun _ => 1) (fun _ => norm_one) hInputs
    let Q (u : U) :=
      let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
        a root pivot).symm u.1.1).val
      let sites (l : Fin n) := (z (sourceRetainedBlock q n l)).2
      let moved := Function.update z contracted ((z contracted).1, -t)
      let V : Matrix (Fin q) (Fin q) ℂ := fun k v =>
        g.value (moved (sourceBlackBlock q n k)) (moved (sourceWhiteBlock q n v))
      jetPositionWeight κ s (Fin.cons (-t) (Function.update sites slot u.1.2)) *
        ‖(1 : ℂ) * (cutoff (sites slot - u.1.2) - cutoff (-t - u.1.2)) *
          ((((s ^ 2) ^ r : ℝ) : ℂ)) *
          sourceShellHistoryValue u.2.1.val a.blackVertex a.whiteVertex u.2.2.val V *
          ∏ i, E i (u.1.1.1 i)‖
    have hQ : Summable Q ∧ (∑' u : U, Q u) ≤ count *
        ((cΓ * sGram) ^ (q - r) * (C * (∏ i, Nt i) * (c₁ * s) ^ r)) := hLocal
    have hEq (u : U) : F (e (t, u)) = Q u := by
      rcases u with ⟨⟨⟨y, x⟩, site⟩, h⟩
      let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
        a root pivot).symm (y, x)).val
      let sample := sourceRGRetainedHistorySample g a h cutoff κ s (configTranslate z t)
        contracted slot 0 (site + t)
      change (s ^ 2)⁻¹ * sample.1 * ‖sample.2‖ *
        ‖jetKernelOneStepInputProduct a K (configTranslate z t)‖ = _
      rw [sourceRGRetainedHistory_sample_reindexPivot g a h root pivot contracted slot cutoff
        κ T.scale_pos K hK t site y x]
      dsimp only [Q, sourceRGRetainedHistorySample]
      simp only [norm_mul, norm_prod, hnorm, E, configTranslate, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (sq_nonneg s) r), one_mul]
      ac_rfl
    have hprod : (∏ i, Nt i) =
        (∏ i ∈ Finset.univ.erase root, N i) * ((2 / b ^ 2) * ∑' y, massAt t y) := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ root)]
      congr 1
      · exact Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi)
      · exact ite_eq_left rfl
    simp_rw [hEq]
    exact ⟨hQ.1, hQ.2.trans_eq (by rw [hprod]; dsimp [B]; ring)⟩
  have hF (u : _) : 0 ≤ F u := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg s))
      (Real.exp_nonneg _)) (norm_nonneg _)) (norm_nonneg _)
  obtain ⟨hSummable, hBound⟩ := sourceRGCenteredPivotSum_of_markedMass (pivot root) κ' s kernel
    (F ∘ e) (fun u => hF (e u)) B hMass (by
      simpa only [Function.comp_apply, massAt, hnorm, kernel, configTranslate] using hfiber)
  refine ⟨e.summable_iff.mp hSummable, ?_⟩
  rw [← e.tsum_eq F]
  simpa only [Function.comp_apply, marked, hnorm, kernel] using hBound

end TiltedIsing.Impl.RG
