-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentOccurrences
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentChargeOccurrences
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentChargeOccurrences
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-! # The fast occurrence order for each prepared charge assignment -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The actual printed fast complement has a unique permutation to its
ordered black and white sublists. The permutation is on occurrences, so
repeated field positions are still counted separately. -/
theorem preparedParentFastOrder_existsUnique {s d : ℕ} (A : PlaneWickDatum s d)
    (black : PlaneSlot A.degree → Bool) :
    let fast := planeInternalSlots A
    ∃! σ : Equiv.Perm (Fin fast.length),
      List.ofFn (fast.get ∘ σ) = fast.filter black ++ fast.filter (fun x => !black x) := by
  classical
  let fast := planeInternalSlots A
  change ∃! σ : Equiv.Perm (Fin fast.length),
    List.ofFn (fast.get ∘ σ) = fast.filter black ++ fast.filter (fun x => !black x)
  let sorted := fast.filter black ++ fast.filter (fun x => !black x)
  have hperm : List.Perm sorted fast := List.filter_append_perm black fast
  have hfast : fast.Nodup := planeInternalSlots_nodup A
  have hsorted : sorted.Nodup := hperm.nodup_iff.mpr hfast
  let fastEnum := List.Nodup.getEquiv fast hfast
  let sortedEnum := List.Nodup.getEquiv sorted hsorted
  let members : {v // v ∈ sorted} ≃ {v // v ∈ fast} :=
    Equiv.subtypeEquivRight fun _ => hperm.mem_iff
  let e := sortedEnum.trans (members.trans fastEnum.symm)
  let σ : Equiv.Perm (Fin fast.length) := (finCongr hperm.length_eq.symm).trans e
  have he (i : Fin sorted.length) : fast.get (e i) = sorted.get i :=
    congrArg Subtype.val (fastEnum.apply_symm_apply (members (sortedEnum i)))
  have hσ : List.ofFn (fast.get ∘ σ) = sorted := by
    rw [List.ofFn_congr hperm.length_eq.symm]
    have hfun : (fun i : Fin sorted.length => (fast.get ∘ σ) (Fin.cast hperm.length_eq i)) =
        sorted.get := by
      funext i
      change fast.get (e (Fin.cast hperm.length_eq.symm (Fin.cast hperm.length_eq i))) = _
      rw [Fin.cast_cast, Fin.cast_eq_self]
      exact he i
    rw [hfun, List.ofFn_get]
  refine ⟨σ, hσ, fun π hπ => ?_⟩
  have hfun := List.ofFn_injective (hπ.trans hσ.symm)
  apply Equiv.ext
  intro i
  exact fastEnum.injective (Subtype.ext (congrFun hfun i))

/-- A fast charge-count imbalance already kills the connected printed
Pfaffian at a fixed selection. The partition keeps its original owners
and the two same-charge blocks vanish under each partition mask. -/
theorem preparedParentConnectedPfaffian_eq_zero_of_fastImbalance {s d : ℕ}
    (A : PlaneWickDatum s d) (black : PlaneSlot A.degree → Bool)
    (C : Leg → Leg → ℂ) (F : PlaneSlot A.degree → PlaneField)
    (hskew : ∀ i j, planeFieldCovariance C (F i) (F j) = -planeFieldCovariance C (F j) (F i))
    (hcharge : ∀ i j, black i = black j → planeFieldCovariance C (F i) (F j) = 0)
    (hbal : ((planeInternalSlots A).filter black).length ≠
      ((planeInternalSlots A).filter (fun x => !black x)).length) :
    planeGroupedConnectedPfaffian C Sigma.fst (planeInternalSlots A) F = 0 := by
  classical
  let fast := planeInternalSlots A
  let blacks := fast.filter black
  let whites := fast.filter (fun x => !black x)
  obtain ⟨σ, hσ, _⟩ := preparedParentFastOrder_existsUnique A black
  change List.ofFn (fast.get ∘ σ) = blacks ++ whites at hσ
  rw [← List.ofFn_get blacks, ← List.ofFn_get whites] at hσ
  unfold planeGroupedConnectedPfaffian
  apply Finset.sum_eq_zero
  intro P _
  let M (u v : PlaneSlot A.degree) : ℂ :=
    if P.part u.1 = P.part v.1 then planeFieldCovariance C (F u) (F v) else 0
  have hM (i j : PlaneSlot A.degree) : M i j = -M j i := by
    by_cases h : P.part i.1 = P.part j.1
    · simpa only [M, ite_eq_left h, ite_eq_left h.symm] using hskew i j
    · simp only [M, ite_eq_right h, ite_eq_right (Ne.symm h), neg_zero]
  have hb (i : Fin blacks.length) : black (blacks.get i) = true :=
    (List.mem_filter.mp (List.get_mem blacks i)).2
  have hw (i : Fin whites.length) : black (whites.get i) = false := by
    simpa using (List.mem_filter.mp (List.get_mem whites i)).2
  have hzero := preparedParent_pfaffian_eq_zero_of_colourImbalance M hM fast
    blacks.get whites.get σ hσ
    (fun i j => by
      dsimp only [M]
      rw [hcharge _ _ ((hb i).trans (hb j).symm), ite_self])
    (fun i j => by
      dsimp only [M]
      rw [hcharge _ _ ((hw i).trans (hw j).symm), ite_self]) hbal
  change _ * planePfaffian M fast.length fast = 0
  rw [hzero, mul_zero]

/-- The pairing of two resolved charge stencils uses the same real
coordinates in every original fast occurrence, including points at
the other sublattice. -/
theorem preparedParentChargeComponent_pairing (j : ℕ) (z : ℂ) (hz : ‖z‖ < 1)
    (α β : Fin 4) (F G : PlaneField) :
    planeFieldCovariance (chartNativeFourierLine j z)
      (preparedParentChargeComponent α F) (preparedParentChargeComponent β G) =
      F.sum (fun v a => G.sum (fun w b =>
        a * chartMajoranaInverseEntry v.2 α * (b * chartMajoranaInverseEntry w.2 β) *
          chartChargeFourierLine j z α β v.1 w.1)) := by
  classical
  simp only [preparedParentChargeComponent, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_smul, smul_eq_mul,
    Finset.mul_sum, preparedParentPhysicalCharge_pairing j z hz]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  ring

/-- Like-charge entries of the actual folded pairing vanish after
resolving the two stencils, prior to any Pfaffian estimate. -/
theorem preparedParentChargeComponent_pairing_eq_zero_of_same_parity
    (j : ℕ) (z : ℂ) (hz : ‖z‖ < 1) (α β : Fin 4)
    (h : α.val % 2 = β.val % 2) (F G : PlaneField) :
    planeFieldCovariance (chartNativeFourierLine j z)
      (preparedParentChargeComponent α F) (preparedParentChargeComponent β G) = 0 := by
  rw [preparedParentChargeComponent_pairing j z hz]
  have hline (x y : Position) : chartChargeFourierLine j z α β x y = 0 := by
    have hb : ¬ (α.val % 2 = 0 ∧ β.val % 2 = 1) := by omega
    have hw : ¬ (β.val % 2 = 0 ∧ α.val % 2 = 1) := by omega
    simp [chartChargeFourierLine, hb, hw]
  simp [Finsupp.sum, hline]

private theorem preparedParentFoldedFieldCovariance_skew (j : ℕ) (z : ℂ)
    (hz : ‖z‖ < 1) (F G : PlaneField) :
    planeFieldCovariance (chartNativeFourierLine j z) F G =
      -planeFieldCovariance (chartNativeFourierLine j z) G F := by
  rw [chartNativeFourierLine_eq_of_norm_lt_one j hz]
  let B := planeFieldCovariance (planeCovariance j z)
  have he : B = -B.flip := by
    refine Finsupp.basisSingleOne.ext fun x => Finsupp.basisSingleOne.ext fun y => ?_
    change B (planeFieldAt x) (planeFieldAt y) = -B (planeFieldAt y) (planeFieldAt x)
    simpa only [B, planeFieldCovariance_at] using planeCovariance_skew_of_norm_lt_one j hz x y
  exact congrArg (fun C : PlaneField →ₗ[ℂ] PlaneField →ₗ[ℂ] ℂ => C F G) he

/-- In the charge expansion of a real prepared parent, discard the
unbalanced fast assignments before the forest is resolved. The surviving
assignments use the unique fast order and the original child stencils. -/
theorem preparedParentChargePfaffian_eq_zero_of_fastImbalance {s d : ℕ}
    (A : PlaneWickDatum s d) (j : ℕ) (z : ℂ) (hz : ‖z‖ < 1)
    (α : PlaneSlot A.degree → Fin 4) (F : PlaneSlot A.degree → PlaneField) :
    let black := fun i => (α i).val % 2 == 0
    ((planeInternalSlots A).filter black).length ≠
        ((planeInternalSlots A).filter (fun x => !black x)).length →
      planeGroupedConnectedPfaffian (chartNativeFourierLine j z) Sigma.fst
        (planeInternalSlots A) (fun i => preparedParentChargeComponent (α i) (F i)) = 0 := by
  intro black hbal
  refine preparedParentConnectedPfaffian_eq_zero_of_fastImbalance
    A black _ _ (fun i k => preparedParentFoldedFieldCovariance_skew j z hz _ _) ?_ hbal
  intro i k h
  apply preparedParentChargeComponent_pairing_eq_zero_of_same_parity j z hz
  change ((α i).val % 2 == 0) = ((α k).val % 2 == 0) at h
  by_cases hi : (α i).val % 2 = 0
  · have ht : ((α i).val % 2 == 0) = true := beq_iff_eq.mpr hi
    have hk : (α k).val % 2 = 0 := beq_iff_eq.mp (h.symm.trans ht)
    rw [hi, hk]
  · have hk : (α k).val % 2 ≠ 0 := by
      intro hk
      have ht : ((α k).val % 2 == 0) = true := beq_iff_eq.mpr hk
      exact hi (beq_iff_eq.mp (h.trans ht))
    omega

/-- Each balanced assignment in the folded parent gives the signed
forest on its actual fast slots. At an off-sublattice occurrence the
matrix entry is still the real-coordinate pairing of the original
stencils. The external shuffle, fast reorder and pair normalization
are kept with their original signs. -/
theorem preparedParentChargeSelected_eq_signedTrees_of_balance {s d : ℕ}
    (A : PlaneWickDatum (s + 1) d) (j : ℕ) (z : ℂ) (hz : ‖z‖ < 1)
    (α : PlaneSlot A.degree → Fin 4) (F : PlaneSlot A.degree → PlaneField)
    (output : Fin (2 * (d + 1)) → Leg)
    (hbal : let black := fun i => (α i).val % 2 == 0
      ((planeInternalSlots A).filter (fun i => !black i)).length =
        ((planeInternalSlots A).filter black).length) :
    let fast := planeInternalSlots A
    let black := fun i => (α i).val % 2 == 0
    let b := (fast.filter black).get
    let w := fun i => (fast.filter (fun i => !black i)).get (Fin.cast hbal.symm i)
    let n := (fast.filter black).length
    let C := chartNativeFourierLine j z
    let F' := fun i => preparedParentChargeComponent (α i) (F i)
    let B := Sigma.fst ∘ b
    let W := Sigma.fst ∘ w
    let M := Matrix.of fun i k => planeFieldCovariance C (F' (b i)) (F' (w k))
    ∃ σ : Equiv.Perm (Fin fast.length),
      List.ofFn (fast.get ∘ σ) = List.ofFn b ++ List.ofFn w ∧
      planeExternalSign A * planeGroupedSelectedCoefficient C Sigma.fst fast A.external F' output =
        (planeExternalSign A * ((σ.sign : ℤ) : ℂ) * pairNormalization n) *
          (∑ S ∈ wickSpanningTrees (V := Fin (s + 1)),
            ∑ c ∈ compatibleContractionHistories S.toList B W,
              (contractionHistorySign c : ℂ) * contractionCovarianceProduct M c *
                ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
                  (wickResidualMatrix S B W M t c).det) *
          planeFieldWordCoefficient (F' ∘ A.external) output := by
  classical
  intro fast black b w n C F' B W M
  obtain ⟨σ, hσ, _⟩ := preparedParentFastOrder_existsUnique A black
  have hw : List.ofFn w = fast.filter (fun i => !black i) :=
    (List.ofFn_congr hbal (fast.filter (fun i => !black i)).get).symm.trans (List.ofFn_get _)
  have hs : List.ofFn (fast.get ∘ σ) = List.ofFn b ++ List.ofFn w := by
    change List.ofFn (fast.get ∘ σ) = fast.filter black ++ fast.filter (fun i => !black i) at hσ
    rw [hw, show List.ofFn b = fast.filter black from List.ofFn_get _]
    exact hσ
  refine ⟨σ, hs, ?_⟩
  have hb (i : Fin n) : (α (b i)).val % 2 = 0 :=
    beq_iff_eq.mp (List.mem_filter.mp (List.get_mem (fast.filter black) i)).2
  have hBB (i k : Fin n) : planeFieldCovariance C (F' (b i)) (F' (b k)) = 0 :=
    preparedParentChargeComponent_pairing_eq_zero_of_same_parity j z hz _ _
      ((hb i).trans (hb k).symm) _ _
  have hskew (i k : PlaneSlot A.degree) :
      planeFieldCovariance C (F' i) (F' k) = -planeFieldCovariance C (F' k) (F' i) :=
    preparedParentFoldedFieldCovariance_skew j z hz _ _
  rw [planeGroupedSelectedCoefficient,
    preparedParent_groupedPfaffian_eq_replica_of_reorder C Sigma.fst fast F' b w σ hs hskew hBB]
  change planeExternalSign A * ((((σ.sign : ℤ) : ℂ) * pairNormalization n *
    gaussianReplicaConnectedMoment B W M) *
      planeFieldWordCoefficient (F' ∘ A.external) output) = _
  rw [gaussianReplicaConnectedMoment_signed_tree_expansion]
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
