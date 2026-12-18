-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedForestPoints
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedReplicaMass
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChargeRow
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSignedFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentFastOrder
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredMass
import all TiltedIsing.Impl.Reference.GMT17PrintedTopFastColors
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentDeterminant
import Mathlib.Tactic

/-! # The offset-independent anchor bound on the original printed point rows -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private noncomputable def mixedPointField {n : ℕ} {degree : Fin n → ℕ}
    (majorana : PlaneSlot degree → Fin 4) (offset : PlaneSlot degree → Position)
    (x : Fin n → Position) (u : PlaneSlot degree) : PlaneField :=
  printedFieldTranslate (x u.1) (planeFieldAt (offset u, majorana u))

private noncomputable def mixedPointSelectionRow {r j d l : ℕ}
    (D : InfraredShellData) (z : ℂ) (A : PlaneWickDatum (r + 2) d)
    (majorana charge : PlaneSlot A.degree → Fin 4) (offset : PlaneSlot A.degree → Position)
    (q : Probe l (2 * (d + 1))) (c : ℂ) (x : Fin (r + 2) → Position) : ℂ :=
  let F := mixedPointField majorana offset x
  c * (preparedParentChargeFastWeight A j z charge F *
    ∏ i, preparedParentRestoredCellFieldTest D q 0 i
      (preparedParentChargeComponent (charge (A.external i)) (F (A.external i))))

private theorem mixedPointSelectionRow_mass_le {r j d l : ℕ}
    (D : InfraredShellData) (hj : 1 ≤ j) (z : ℂ) (hz : ‖z‖ < 1)
    (A : PlaneWickDatum (r + 2) d) (majorana charge : PlaneSlot A.degree → Fin 4)
    (hjl : j ≤ l) (q : Probe l (2 * (d + 1))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (offset : PlaneSlot A.degree → Position) (c : ℂ),
      Summable (fun x => ‖mixedPointSelectionRow (j := j) D z A majorana charge offset q c x‖) ∧
      (∑' x, ‖mixedPointSelectionRow (j := j) D z A majorana charge offset q c x‖) ≤ ‖c‖ * K := by
  classical
  let fast := planeInternalSlots A
  let black (u : PlaneSlot A.degree) := (charge u).val % 2 == 0
  let l := fast.filter black
  let w := fast.filter (fun u => !black u)
  by_cases hEmpty : fast.isEmpty
  · refine ⟨0, le_rfl, fun offset c => ?_⟩
    simp [mixedPointSelectionRow, preparedParentChargeFastWeight_eq_pfaffian _ _ _ hz,
      ← show fast = planeInternalSlots A from rfl, hEmpty]
  by_cases hbal : w.length = l.length
  · let b (i : Fin l.length) := l.get i
    let v (i : Fin l.length) := w.get (Fin.cast hbal.symm i)
    let e := A.external
    let G := chartNativeFourierLine j z
    obtain ⟨σ, hσ, _⟩ := preparedParentFastOrder_existsUnique A black
    have hsort : List.ofFn (fast.get ∘ σ) = List.ofFn b ++ List.ofFn v := by
      have hv : List.ofFn v = w := (List.ofFn_congr hbal w.get).symm.trans (List.ofFn_get w)
      rw [show List.ofFn b = l from List.ofFn_get l, hv]
      exact hσ
    have hB (i : Fin l.length) : (charge (b i)).val % 2 = 0 :=
      beq_iff_eq.mp (List.mem_filter.mp (List.get_mem l i)).2
    have hW (i : Fin l.length) : (charge (v i)).val % 2 = 1 := by
      have hh : (!black (v i)) = true :=
        (List.mem_filter.mp (List.get_mem w (Fin.cast hbal.symm i))).2
      by_contra hn
      have he : (charge (v i)).val % 2 = 0 := by omega
      simp [black, he] at hh
    let F (i k : Fin l.length) := mixedChargeFastPacket j hj z hz (charge (b i)) (charge (v k))
    let L (i : Fin (2 * d + 1 + 1)) := mixedChargeSlowPacket_of_le hj hjl q i (charge (e i))
    let K (σ : Equiv.Perm (Fin l.length)) :=
      ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ *
        ∑' u : (Fin l.length ⊕ Fin (2 * d + 1 + 1)) → Position,
          ∏ i, ‖packetAt (Sum.elim (fun i => F (σ i) i) L i) (u i)‖
    let p (u : PlaneSlot A.degree) := chartMajoranaInverseEntry (majorana u) (charge u)
    let ε := planeExternalSign A * ((σ.sign : ℤ) : ℂ) * pairNormalization l.length
    let K₀ := ‖(∏ u, p u) * ε‖
    refine ⟨K₀ * ∑ σ, K σ, mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (norm_nonneg _) (tsum_nonneg fun _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)),
      fun offset c => ?_⟩
    let a (x : Fin (r + 2) → Position) (u : PlaneSlot A.degree) :=
      fermiPhase (majorana u) (x u.1) * p u
    let H (x : Fin (r + 2) → Position) (u : PlaneSlot A.degree) :=
      preparedParentPhysicalCharge (charge u) (offset u + x u.1)
    let B (x : Fin (r + 2) → Position) := c * (∏ u, a x u) * ε
    let f (i k : Fin l.length) := offset (b i) - offset (v k)
    let s (i : Fin (2 * d + 1 + 1)) := offset (e i) - chartCellSite (charge (e i)) 0
    let M (x : Fin (r + 2) → Position) := Matrix.of fun i k =>
      packetAt (F i k) (f i k + x (b i).1 - x (v k).1)
    have hA (x : Fin (r + 2) → Position) : ‖B x‖ ≤ ‖c‖ * K₀ := by
      simp only [B, K₀, norm_mul, a, norm_prod, fermiPhase, norm_positionCharacter_eq_one, one_mul]
      exact (mul_assoc _ _ _).le
    have hrow (x : Fin (r + 2) → Position) :
        mixedPointSelectionRow (j := j) D z A majorana charge offset q c x =
          B x * gaussianReplicaConnectedMoment (Sigma.fst ∘ b) (Sigma.fst ∘ v) (M x) *
            ∏ i, packetAt (L i) (s i + x (e i).1) := by
      have hf : (fun u => preparedParentChargeComponent (charge u) (mixedPointField majorana offset x u)) =
          fun u => a x u • H x u := by
        funext u
        change preparedParentChargeComponent (charge u)
          (printedFieldTranslate (x u.1) (planeFieldAt (offset u, majorana u))) = _
        rw [printedFieldTranslate_at, map_smul]
        simp only [preparedParentChargeComponent, planeFieldAt, Finsupp.linearCombination_single,
          smul_smul, one_mul, H, a, p]
      have hp (u k : PlaneSlot A.degree) : planeFieldCovariance G (H x u) (H x k) =
          chartChargeFourierLine j z (charge u) (charge k)
            (offset u + x u.1) (offset k + x k.1) :=
        preparedParentPhysicalCharge_pairing j z hz _ _ _ _
      have hBB (i k : Fin l.length) : planeFieldCovariance G (H x (b i)) (H x (b k)) = 0 := by
        rw [hp]
        simp [chartChargeFourierLine, hB i, hB k]
      have hM : (Matrix.of fun i k => planeFieldCovariance G (H x (b i)) (H x (v k))) = M x := by
        ext i k
        simp only [Matrix.of_apply, hp, M]
        rw [show f i k + x (b i).1 - x (v k).1 =
          (offset (b i) + x (b i).1) - (offset (v k) + x (v k).1) by dsimp only [f]; abel]
        exact (mixedChargeFastPacket_at j hj z hz _ _ (hB i) (hW k) _ _).symm
      have hL (i : Fin (2 * d + 1 + 1)) :
          preparedParentRestoredCellFieldTest D q 0 i (H x (e i)) =
            packetAt (L i) (s i + x (e i).1) := by
        rw [show s i + x (e i).1 = offset (e i) + x (e i).1 - chartCellSite (charge (e i)) 0 by
          dsimp only [s]; abel]
        exact (mixedChargeSlowPacket_at_of_le D hj hjl q i _ _).symm
      have hslots := ((planeSlots_perm_selected A).map (a x)).prod_eq
      have hset : (planeSlots A.degree).toFinset = Finset.univ := by
        ext u
        simp only [List.mem_toFinset, planeSlots_mem, Finset.mem_univ]
      rw [← List.prod_toFinset (a x) (planeSlots_nodup A.degree), hset] at hslots
      simp only [List.map_append, List.prod_append, List.map_ofFn, List.prod_ofFn] at hslots
      simp only [mixedPointSelectionRow, preparedParentChargeFastWeight_eq_pfaffian _ _ _ hz,
        ← show fast = planeInternalSlots A from rfl, ite_eq_right hEmpty]
      rw [hf, groupedPfaffian_smul_slots]
      have hret (i : Fin (2 * (d + 1))) :
          preparedParentChargeComponent (charge (A.external i)) (mixedPointField majorana offset x (A.external i)) =
            a x (A.external i) • H x (A.external i) := congrFun hf (A.external i)
      simp only [hret, map_smul, smul_eq_mul, Finset.prod_mul_distrib]
      rw [preparedParent_groupedPfaffian_eq_replica_of_reorder G Sigma.fst fast
        (H x) b v σ hsort (fun i k => preparedParentFoldedFieldCovariance_skew j z hz _ _) hBB, hM]
      simp only [B, ε, hslots, Function.comp_apply, e, hL, fast]
      ring_nf
      rfl
    have h := printedPreparedReplicaAnchor_mass_le (Sigma.fst ∘ b) (Sigma.fst ∘ v)
      (Sigma.fst ∘ e) f s F L B hA
    simp only [Function.comp_apply] at h
    simp_rw [hrow]
    refine ⟨h.1, ?_⟩
    rw [← mul_assoc]
    exact h.2
  · refine ⟨0, le_rfl, fun offset c => ?_⟩
    have hbad : l.length ≠ w.length := Ne.symm hbal
    simp only [mixedPointSelectionRow, preparedParentChargeFastWeight_eq_pfaffian _ _ _ hz,
      preparedParentChargePfaffian_eq_zero_of_fastImbalance A j z hz charge _ hbad,
      mul_zero, ite_self, zero_mul, norm_zero, summable_zero, tsum_zero, le_refl, and_self]

end TiltedIsing.Impl.Reference.GMT17Printed
