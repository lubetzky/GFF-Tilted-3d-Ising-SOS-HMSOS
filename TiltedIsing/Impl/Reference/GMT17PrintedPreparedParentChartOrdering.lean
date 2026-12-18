-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentChartDeterminant
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopSelectedWick
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentChartDeterminant
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Tactic

/-! # Sorting the actual prepared parent's fast complement -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.Grassmann

/-- Stable permutation putting the black fast occurrences first. -/
noncomputable def fastColourPermutation {ι : Type*}
    (fast : List ι) (hn : fast.Nodup) (colour : ι → Bool) :
    Equiv.Perm (Fin fast.length) := by
  classical
  let G := fast.filter colour ++ fast.filter (fun i => !(colour i))
  have hG : G.Perm fast := List.filter_append_perm colour fast
  let E := List.Nodup.getEquiv fast hn
  let F := List.Nodup.getEquiv G (hG.nodup_iff.mpr hn)
  let I : {a // a ∈ G} ≃ {a // a ∈ fast} :=
    Equiv.subtypeEquivRight (fun _ => hG.mem_iff)
  exact (finCongr hG.length_eq.symm).trans (F.trans (I.trans E.symm))

private theorem fastColourPermutation_ofFn {ι : Type*}
    (fast : List ι) (hn : fast.Nodup) (colour : ι → Bool) :
    List.ofFn (fast.get ∘ fastColourPermutation fast hn colour) =
      fast.filter colour ++ fast.filter (fun i => !(colour i)) := by
  classical
  let G := fast.filter colour ++ fast.filter (fun i => !(colour i))
  have hG : G.Perm fast := List.filter_append_perm colour fast
  let E := List.Nodup.getEquiv fast hn
  let F := List.Nodup.getEquiv G (hG.nodup_iff.mpr hn)
  let I : {a // a ∈ G} ≃ {a // a ∈ fast} :=
    Equiv.subtypeEquivRight (fun _ => hG.mem_iff)
  have he (i : Fin fast.length) :
      fast.get (fastColourPermutation fast hn colour i) = G.get (Fin.cast hG.length_eq.symm i) := by
    exact congrArg Subtype.val (E.apply_symm_apply (I (F (Fin.cast hG.length_eq.symm i))))
  calc
    _ = List.ofFn (fun i => G.get (Fin.cast hG.length_eq.symm i)) :=
      congrArg List.ofFn (funext he)
    _ = G := (List.ofFn_congr hG.length_eq G.get).symm.trans (List.ofFn_get G)

/-- The selected complement retains each distinguishable slot once. -/
theorem planeInternalSlots_nodup {r m : ℕ} (A : PlaneWickDatum r m) :
    (planeInternalSlots A).Nodup :=
  (planeSlots_nodup A.degree).filter _

/-- The colour split is computed from the actual complement. The signed
forest sum needs only a balance check at this fixed selection. -/
theorem preparedParent_chartSelected_eq_signedTrees_of_balance
    (D : InfraredShellData) {j s m : ℕ}
    (h : Hist j) (hz : ‖KernelChart.z h‖ < 1)
    (A : PlaneWickDatum (s + 1) m) (l : PlaneSlot A.degree → Fin 4 × Position)
    (output : Fin (2 * (m + 1)) → Leg) :
    let fast := planeInternalSlots A
    let black := fun i => decide ((l i).1.val % 2 = 0)
    let bs := fast.filter black
    let ws := fast.filter (fun i => !(black i))
    ∀ hbal : bs.length = ws.length,
    let σ := fastColourPermutation fast (planeInternalSlots_nodup A) black
    let F := fun i => chartGroupedFieldLift (Finsupp.single (l i) 1)
    let g := ((chartCellCandidate D).pair h).value
    let b := bs.get
    let w := fun i => ws.get (Fin.cast hbal i)
    let B := fun i => (b i).1
    let W := fun i => (w i).1
    let M := Matrix.of fun i k =>
      g (chartZeroJetSite (l (b i)).1 (l (b i)).2) (chartZeroJetSite (l (w k)).1 (l (w k)).2)
    planeExternalSign A *
        planeGroupedSelectedCoefficient (planeCovariance j (KernelChart.z h))
          Sigma.fst fast A.external F output =
      (planeExternalSign A * ((σ.sign : ℤ) : ℂ) * pairNormalization bs.length) *
        (∑ S ∈ wickSpanningTrees (V := Fin (s + 1)),
          ∑ c ∈ compatibleContractionHistories S.toList B W,
            (contractionHistorySign c : ℂ) * contractionCovarianceProduct M c *
              ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
                (wickResidualMatrix S B W M t c).det) *
        planeFieldWordCoefficient (F ∘ A.external) output := by
  intro fast black bs ws hbal σ F g b w B W M
  have hsort : List.ofFn (fast.get ∘ σ) = List.ofFn b ++ List.ofFn w := by
    have hf := fastColourPermutation_ofFn fast (planeInternalSlots_nodup A) black
    have hw : List.ofFn w = ws := by
      exact (List.ofFn_congr hbal.symm ws.get).symm.trans (List.ofFn_get ws)
    rw [show List.ofFn b = bs from List.ofFn_get bs, hw]
    exact hf
  have hblack (i : Fin bs.length) : (l (b i)).1.val % 2 = 0 := by
    simpa only [black, decide_eq_true_eq] using (List.mem_filter.mp (List.get_mem bs i)).2
  have hwhite (i : Fin bs.length) : (l (w i)).1.val % 2 = 1 := by
    have hi := (List.mem_filter.mp (List.get_mem ws (Fin.cast hbal i))).2
    simp only [black, Bool.not_eq_true', decide_eq_false_iff_not] at hi
    change (l (ws.get (Fin.cast hbal i))).1.val % 2 = 1
    omega
  exact preparedParent_chartSelected_eq_signedTrees_of_reorder D h hz A l b w σ
    hsort hblack hwhite output

/-- The cases omitted by the balanced chart occurrence type vanish in
each connected mask, at the same selection and positions. -/
theorem preparedParent_chartSelected_eq_zero_of_imbalance
    (D : InfraredShellData) {j s m : ℕ}
    (h : Hist j) (hz : ‖KernelChart.z h‖ < 1)
    (A : PlaneWickDatum (s + 1) m) (l : PlaneSlot A.degree → Fin 4 × Position)
    (output : Fin (2 * (m + 1)) → Leg) :
    let fast := planeInternalSlots A
    let black := fun i => decide ((l i).1.val % 2 = 0)
    (fast.filter black).length ≠ (fast.filter (fun i => !(black i))).length →
      planeGroupedSelectedCoefficient (planeCovariance j (KernelChart.z h))
        Sigma.fst fast A.external (fun i => chartGroupedFieldLift (Finsupp.single (l i) 1)) output =
        0 := by
  classical
  intro fast black hbal
  let bs := fast.filter black
  let ws := fast.filter (fun i => !(black i))
  let σ := fastColourPermutation fast (planeInternalSlots_nodup A) black
  have hsort : List.ofFn (fast.get ∘ σ) = List.ofFn bs.get ++ List.ofFn ws.get := by
    rw [List.ofFn_get, List.ofFn_get]
    exact fastColourPermutation_ofFn fast (planeInternalSlots_nodup A) black
  have hblack (i : Fin bs.length) : (l (bs.get i)).1.val % 2 = 0 := by
    simpa only [black, decide_eq_true_eq] using (List.mem_filter.mp (List.get_mem bs i)).2
  have hwhite (i : Fin ws.length) : (l (ws.get i)).1.val % 2 = 1 := by
    have hi := (List.mem_filter.mp (List.get_mem ws i)).2
    simp only [black, Bool.not_eq_true', decide_eq_false_iff_not] at hi
    omega
  let F := fun i => chartGroupedFieldLift (Finsupp.single (l i) 1)
  let C := planeCovariance j (KernelChart.z h)
  have he : planeGroupedConnectedPfaffian C Sigma.fst fast F = 0 := by
    unfold planeGroupedConnectedPfaffian
    apply Finset.sum_eq_zero
    intro P _
    let K := fun i k : PlaneSlot A.degree =>
      if P.part i.1 = P.part k.1 then chartGroupedPointPairing D h (l i) (l k) else 0
    have hK (i k : PlaneSlot A.degree) :
        (if P.part i.1 = P.part k.1 then planeFieldCovariance C (F i) (F k) else 0) = K i k := by
      rw [chartPoint_pairing D h hz]
    have hskew (i k : PlaneSlot A.degree) : K i k = -K k i := by
      simp only [K, chartGroupedPointPairing]
      by_cases hh : P.part i.1 = P.part k.1
      · simp only [ite_eq_left hh, ite_eq_left hh.symm, neg_sub]
      · simp only [ite_eq_right hh, ite_eq_right (Ne.symm hh), neg_zero]
    have hmono (i k : PlaneSlot A.degree)
        (hc : (l i).1.val % 2 = (l k).1.val % 2) : K i k = 0 := by
      have h₁ : ¬ ((l i).1.val % 2 = 0 ∧ (l k).1.val % 2 = 1) := by omega
      have h₂ : ¬ ((l k).1.val % 2 = 0 ∧ (l i).1.val % 2 = 1) := by omega
      simp only [K, chartGroupedPointPairing,
        chartPoint_pairing_zero_of_not_black_white D h (l i) (l k) h₁,
        chartPoint_pairing_zero_of_not_black_white D h (l k) (l i) h₂,
        sub_self, ite_self]
    have hb (i k : Fin bs.length) : K (bs.get i) (bs.get k) = 0 :=
      hmono _ _ ((hblack i).trans (hblack k).symm)
    have hw (i k : Fin ws.length) : K (ws.get i) (ws.get k) = 0 :=
      hmono _ _ ((hwhite i).trans (hwhite k).symm)
    simp only [hK, preparedParent_pfaffian_eq_zero_of_colourImbalance K hskew fast
      bs.get ws.get σ hsort hb hw hbal, mul_zero]
  change planeGroupedSelectedCoefficient C Sigma.fst fast A.external F output = 0
  rw [planeGroupedSelectedCoefficient, he, zero_mul]

end TiltedIsing.Impl.Reference.GMT17Printed
