-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourcePivotSummation
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceContractedHistoryTranslate
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedHistoryContractedMass
import Mathlib.Tactic

/-! # Physical mass of the contracted Wick subtraction -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- The signed contracted subtraction is summable in the original
occurrence positions and Wick histories. The ordinary endpoint
budgets are pinned. The marked endpoint is summed over all positions
relative to the physical source and includes the reserve for the two
possible contracted moves (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGContractedHistories_physicalMass_of_rows
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ s c₁ κGram sGram cGram cΓ C b : ℝ}
    (T : SourceRGTreeRowControl g κ s c₁)
    (S : JetKernelTreeShellControl g κGram sGram cGram cΓ)
    (hsGram : sGram ≤ 1) (hC : 0 ≤ C) (hb : 0 < b)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (root : Fin (r + 1)) (pivot : (j : Fin (r + 1)) → Fin (a.words j).length)
    (first second : Fin (a.words root).length)
    {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) (hRL : R ≤ L * s)
    (hD : S.HasDisplacementBound R)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (hK : ∀ i, i ≠ root → ∀ α x t, ‖K i α (fun f => x f + t)‖ = ‖K i α x‖)
    (N : Fin (r + 1) → ℝ) :
    let Y (i : Fin (r + 1)) := {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
      (y (pivot i)).2 = 0}
    let H := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
    (∀ (h : H) (y : (i : Fin (r + 1)) → Y i) (v : {i : Fin (r + 1) // i ≠ root}),
      ∀ (black : Bool) (u : ℤ × ℤ),
      let row t := sourceRGSelectedAxisRow g κ s
        (jetKernelOneStepParentEndpoints a h root pivot y v t) black u
      Summable row ∧ (∑' t, row t) ≤ C * s * (s * ‖rgIntegerDisplacement u‖)) →
    let coeff (i : Fin (r + 1)) (y : Fin (a.words i).length → JetLeg × (ℤ × ℤ)) :=
      (((s ^ 2)⁻¹ : ℝ) : ℂ) * K i (fun f => (y f).1) (fun f => (y f).2)
    let ordinary (i : Fin (r + 1)) (y : Y i) :=
      ‖coeff i y.val‖ * jetPositionWeight κ s (fun f => (y.val f).2)
    (∀ i, i ≠ root → Summable (ordinary i) ∧ (∑' y, ordinary i y) ≤ N i) →
    let κ' := κ + b * Real.sqrt (Real.sqrt 2)
    let marked (y : Fin (a.words root).length → JetLeg × (ℤ × ℤ)) :=
      ‖coeff root y‖ * jetPositionWeight κ' s (Fin.cons (0 : ℤ × ℤ) (fun f => (y f).2))
    Summable marked →
    let black := sourceRGOccurrenceInBlock (sourceBlackBlock q n) ((a.words root).get first)
    let white := sourceRGOccurrenceInBlock (sourceWhiteBlock q n) ((a.words root).get second)
    let F (u : (Fin (q + q + n) → JetLeg × (ℤ × ℤ)) × H) :=
      (s ^ 2)⁻¹ * (jetPositionWeight κ s
        (Fin.cons (0 : ℤ × ℤ) (fun f => (u.1 (sourceRetainedBlock q n f)).2)) *
        ‖sourceRGContractedHistoryDifference g a u.2 u.1 black white 0‖) *
        ‖jetKernelOneStepInputProduct a K u.1‖
    Summable F ∧
      (∑' u, F u) ≤
        ((Nat.card (JetKernelOneStepAssignedWickTrees
          (fun v => Nat.card {f : Fin q ⊕ Fin q //
            Sum.elim a.blackVertex a.whiteVertex f = v})) : ℝ) *
          ((cΓ * sGram) ^ (q - r) * ((4 * L + 2) * (2 / b ^ 2) *
            (∏ i ∈ Finset.univ.erase root, N i) * (max C c₁ * s) ^ r))) *
        ∑' y, marked y := by
  classical
  intro Y H hrow coeff ordinary hOrd κ' marked hMarked black white F
  let X := {x : Fin (r + 1) → ℤ × ℤ // x root = 0}
  let U := (((i : Fin (r + 1)) → Y i) × X) × H
  let spatial := jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ) a root pivot
  let global := (Equiv.prodComm _ _).trans
    ((spatial.symm.prodCongr (Equiv.refl _)).trans
      (pinnedTranslationEquiv ((a.words root).get (pivot root))))
  let e : (ℤ × ℤ) × U ≃ (Fin (q + q + n) → JetLeg × (ℤ × ℤ)) × H :=
    (Equiv.prodAssoc _ _ _).symm.trans (global.prodCongr (Equiv.refl _))
  let count : ℝ := Nat.card (JetKernelOneStepAssignedWickTrees
    (fun v => Nat.card {f : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex f = v}))
  let B := count * ((cΓ * sGram) ^ (q - r) * ((4 * L + 2) * (2 / b ^ 2) *
    (∏ i ∈ Finset.univ.erase root, N i) * (max C c₁ * s) ^ r))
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
    let Nt (i : Fin (r + 1)) := if i = root then ∑' y, massAt t y else N i
    have ht : Summable (massAt t) := by
      simpa only [massAt, hnorm, kernel, configTranslate, mul_comm] using hAt t
    have hAtEq (y : Y root) : ‖E root y‖ *
        jetPositionWeight κ' s (Fin.cons (-t) (fun f => (y.val f).2)) = massAt t y := by
      simp [E, massAt]
    have hOrd' (i : Fin (r + 1)) (hi : i ≠ root) :
        let A (y : Y i) := ‖E i y‖ * jetPositionWeight κ s (fun f => (y.val f).2)
        Summable A ∧ (∑' y, A y) ≤ Nt i := by
      have hzero (y : Y i) : configTranslate y.val (0 : ℤ × ℤ) = y.val := by
        funext f
        simp [configTranslate]
      simpa only [E, Nt, ite_eq_right hi, hzero, ordinary] using hOrd i hi
    have hLocal := sourceRGCenteredHistories_signedContractedMass_of_markedMoment
      T S hsGram hC hb a root pivot first second (-t) hR hL hRL hD hrow
      E Nt (fun _ => 1) (fun _ => norm_one) hOrd'
      (ht.congr fun y => (hAtEq y).symm)
      (by
        simp only [Nt, ite_true]
        exact le_of_eq (tsum_congr hAtEq))
    let Q (u : U) :=
      let z := (spatial.symm u.1).val
      let V : Matrix (Fin q) (Fin q) ℂ := fun k l =>
        g.value (z (sourceBlackBlock q n k)) (z (sourceWhiteBlock q n l))
      let V' : Matrix (Fin q) (Fin q) ℂ := fun k l =>
        g.value (sourceShellHistoryMoveSite (z ∘ sourceBlackBlock q n) black (-t) k)
          (sourceShellHistoryMoveSite (z ∘ sourceWhiteBlock q n) white (-t) l)
      let value (A : Matrix (Fin q) (Fin q) ℂ) :=
        sourceShellHistoryValue u.2.1.val a.blackVertex a.whiteVertex u.2.2.val A
      let factor := (1 : ℂ) * (((s ^ 2) ^ r : ℝ) : ℂ) * ∏ i, E i (u.1.1 i)
      jetPositionWeight κ s (Fin.cons (-t) (fun f => (z (sourceRetainedBlock q n f)).2)) *
        ‖factor * value V - factor * value V'‖
    have hQ : Summable Q ∧ (∑' u : U, Q u) ≤ count *
        ((cΓ * sGram) ^ (q - r) * ((4 * L + 2) * (2 / b ^ 2) *
          (∏ i, Nt i) * (max C c₁ * s) ^ r)) := hLocal
    have hEq (u : U) : F (e (t, u)) = Q u := by
      rcases u with ⟨⟨y, x⟩, h⟩
      let z := (spatial.symm (y, x)).val
      change F (configTranslate z t, h) = _
      unfold F
      rw [sourceRGContractedHistoryDifference_reindexPivot g a h root pivot black white κ
        T.scale_pos K hK t y x]
      dsimp only [Q, sourceRGContractedHistoryDifference]
      simp only [one_mul, ← mul_sub, norm_mul, norm_prod, hnorm, E, configTranslate,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sq_nonneg s) r)]
      ac_rfl
    have hprod : (∏ i, Nt i) = (∏ i ∈ Finset.univ.erase root, N i) * ∑' y, massAt t y := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ root)]
      congr 1
      · exact Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi)
      · exact ite_eq_left rfl
    simp_rw [hEq]
    exact ⟨hQ.1, hQ.2.trans_eq (by rw [hprod]; dsimp [B]; ring)⟩
  have hF (u : _) : 0 ≤ F u :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg s))
      (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))) (norm_nonneg _)
  obtain ⟨hSummable, hBound⟩ := sourceRGCenteredPivotSum_of_markedMass (pivot root) κ' s kernel
    (F ∘ e) (fun u => hF (e u)) B hMass (by
      simpa only [Function.comp_apply, massAt, hnorm, kernel, configTranslate] using hfiber)
  refine ⟨e.summable_iff.mp hSummable, ?_⟩
  rw [← e.tsum_eq F]
  simpa only [Function.comp_apply, marked, hnorm, kernel] using hBound

end TiltedIsing.Impl.RG
