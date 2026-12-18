-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFibreAddresses
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchorTransport
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredWords
import TiltedIsing.Impl.Reference.GMT17NativeChartReadouts
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareMass
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredMass
import Mathlib.Tactic

/-! # Common packet tests of the original bare occurrence -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

private theorem bareMajorana_inverse (x : Position) (α : Fin 4) :
    (∑ γ, constantSiteVector x γ * chartMajoranaInverseEntry γ α) =
      chartConstantSiteVector x α := by
  let C : Matrix Unit (Fin 4) ℂ := Matrix.of fun _ β => chartConstantSiteVector x β
  let A : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of chartMajoranaEntry
  let B : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of chartMajoranaInverseEntry
  have hA (γ : Fin 4) : (C * A) () γ = constantSiteVector x γ :=
    chartConstantSiteVector_reconstruct x γ
  have hAB : A * B = 1 := chartMajoranaInverseEntry_mul.1
  have h := congrFun (congrFun
    (show (C * A) * B = C by rw [Matrix.mul_assoc, hAB, Matrix.mul_one]) ()) α
  change (∑ γ, (C * A) () γ * B γ α) = C () α at h
  simpa only [hA, C, B, Matrix.of_apply] using h

/-- On the common test, each phased bare occurrence is exactly the
charge coefficient of its original physical site times its packet.
The site-parity mask is the one used by the actual bare term. -/
theorem printedPreparedBareField_chargePacket (D : InfraredShellData)
    {j n : ℕ} (hj : 1 ≤ j) (q : Probe j n) (i : Fin n) (x t : Position) :
    preparedParentRestoredCellFieldTest D q t i (bareFieldAt x) =
      chartConstantSiteVector (x + t) (q.color i) *
        packetAt (q.packet i) (x + t - chartCellSite (q.color i) 0) := by
  classical
  rw [← preparedParent_restoredCellFieldTest_eq D hj]
  have h (γ : Fin 4) :
      fieldTest (preparedParentChargeProbe q (fun _ => γ)) i
        (printedFieldTranslate t (bareFieldAt x)) =
      constantSiteVector (x + t) γ *
        (chartMajoranaInverseEntry γ (q.color i) *
          packetAt (q.packet i) (x + t - chartCellSite (q.color i) 0)) := by
    have ht (δ : Fin 4) :
        fieldTest (preparedParentChargeProbe q (fun _ => γ)) i
          (printedFieldTranslate t (planeFieldAt (x, δ))) =
          fermiPhase δ t * (if δ = γ then chartMajoranaInverseEntry γ (q.color i) *
            packetAt (q.packet i) (x + t - chartCellSite (q.color i) 0) else 0) := by
      rw [printedFieldTranslate_at, map_smul, smul_eq_mul]
      simp only [fieldTest, planeFieldAt, Finsupp.linearCombination_single, one_smul,
        preparedParentChargeProbe, preparedParentChargePacket_at]
    simp only [bareFieldAt, map_sum, map_smul, smul_eq_mul, ht]
    rw [Finset.sum_eq_single γ]
    · simp only [ite_true, constantSiteVector, fermiPhase_add]
      ring
    · intro δ _ hδ
      simp only [ite_eq_right hδ, mul_zero]
    · simp
  simp_rw [h, ← mul_assoc]
  rw [← Finset.sum_mul, bareMajorana_inverse]

private theorem bareRootedGeometry_eq_translatedPermutations
    (e : BareEndpoint) (x : Fin (2 * (e.degree + 1)) → Position)
    (he : Function.Injective e.sites) :
    ((2 * (e.degree + 1)).factorial : ℂ) * chartRootedGeometry e.sites x 0 =
      ∑ σ : Equiv.Perm (Fin (2 * (e.degree + 1))), (Equiv.Perm.sign σ : ℂ) *
        ∑' t : Position, if ∀ i, t + e.sites (σ i) = x i then (1 : ℂ) else 0 := by
  classical
  let n := 2 * (e.degree + 1)
  let B (σ : Equiv.Perm (Fin n)) (t : Position) : ℂ :=
    if ∀ i, t + e.sites (σ i) = x i then 1 else 0
  have hprod (σ : Equiv.Perm (Fin n)) (t : Position) :
      (∏ i, if t + e.sites (σ i) = x i then (1 : ℂ) else 0) = B σ t := by
    by_cases h : ∀ i, t + e.sites (σ i) = x i
    · simp [B, h]
    · obtain ⟨i, hi⟩ := not_forall.mp h
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]
      exact (ite_eq_right h).symm
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  change (n.factorial : ℂ) * chartRootedGeometry e.sites x 0 =
    ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) * ∑' t, B σ t
  have hgeom : chartRootedGeometry e.sites x 0 = (n.factorial : ℂ)⁻¹ *
      ∑ i, ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) * B σ (x 0 - e.sites i) := by
    unfold chartRootedGeometry chartWordGeometry
    rw [Finset.mul_sum]
    simp only [Matrix.det_apply', Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg ((n.factorial : ℂ)⁻¹ * ·)
    apply Finset.sum_congr rfl
    intro σ _
    exact congrArg ((Equiv.Perm.sign σ : ℂ) * ·) (hprod σ (x 0 - e.sites i))
  rw [hgeom, ← mul_assoc, mul_inv_cancel₀ hn, one_mul, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_eq_single (σ 0), tsum_eq_single (x 0 - e.sites (σ 0))]
  · intro t ht
    apply ite_eq_right
    intro hx
    exact ht (eq_sub_of_add_eq (hx 0))
  · intro i _ hi
    apply ite_eq_right
    intro hx
    apply hi
    apply he
    have h := hx 0
    calc
      e.sites i = x 0 - (x 0 - e.sites i) := by abel
      _ = x 0 - (x 0 - e.sites i) + (x 0 - e.sites i + e.sites (σ 0)) - x 0 := by rw [h]; abel
      _ = e.sites (σ 0) := by abel
  · simp

/-- The coefficient at the original bare address has the same translated
permutations as the printed word. The chart value carries the ordered
coefficient even before testing and taking the shell-one remainder. -/
theorem printedPreparedBareTerm_eq_translatedPermutations
    (a : ℝ) (e : BareEndpoint) (he : Function.Injective e.sites)
    (α : Fin (2 * (e.degree + 1)) → Fin 4)
    (x : Fin (2 * (e.degree + 1)) → Position) :
    let y := fun i => chartCellSite (α i) (x i)
    (printedPreparedBareTerm a e).value _ (fun i => (α i, JetMultiIndex.zero)) x =
      e.activity a * (∑ σ : Equiv.Perm (Fin (2 * (e.degree + 1))),
        (Equiv.Perm.sign σ : ℂ) *
          ∑' t : Position, if ∀ i, t + e.sites (σ i) = y i then (1 : ℂ) else 0) *
        ∏ i, chartCellWeight (α i) (x i) := by
  intro y
  rw [printedPreparedBareTerm_value]
  calc
    _ = e.activity a * (((2 * (e.degree + 1)).factorial : ℂ) *
        chartRootedGeometry e.sites y 0) * ∏ i, chartCellWeight (α i) (x i) := by ring
    _ = _ := by rw [bareRootedGeometry_eq_translatedPermutations e y he]

/-- The shell-one unary bare plaquette, before receiving subtraction,
has the printed four-leg packet sum with its original activity and
permutation signs. The same anchor identity covers each bare contour
in its native degree. -/
theorem printedPreparedBareEndpoint_chargePacket_hasSum (D : InfraredShellData)
    {j : ℕ} (hj : 1 ≤ j) (a : ℝ) (e : BareEndpoint)
    (q : Probe j (2 * (e.degree + 1))) :
    HasSum (fun t : Position => e.activity a *
      (Matrix.of fun i k : Fin (2 * (e.degree + 1)) =>
        let x := e.sites i + t
        chartConstantSiteVector x (q.color k) *
          packetAt (q.packet k) (x - chartCellSite (q.color k) 0)).det)
      (∑ γ : Fin (2 * (e.degree + 1)) → Fin 4,
        torusPairing (preparedParentChargeProbe q γ)
          ((e.words a 0).symbol e.degree γ)) := by
  classical
  let F (i : Fin (2 * (e.degree + 1))) := bareFieldAt (e.sites i)
  have hs (γ : Fin (2 * (e.degree + 1)) → Fin 4) :
      HasSum (fun t => e.activity a *
        wordTest (preparedParentChargeProbe q γ) (fun i => printedFieldTranslate t (F i)))
        (torusPairing (preparedParentChargeProbe q γ) ((e.words a 0).symbol e.degree γ)) := by
    have hh := (preparedParent_wordTest_hasSum_anchors
      (preparedParentChargeProbe q γ) F).mul_left (e.activity a)
    rw [← torusPairing_const_mul] at hh
    convert hh using 2
    funext k
    simp [BareEndpoint.words, TreeWords.symbol, preparedParentChargeProbe, F]
  exact (hasSum_sum (s := Finset.univ) fun γ _ => hs γ).congr_fun fun t => by
    rw [← Finset.mul_sum, preparedParent_wordTest_chargeSum D hj]
    apply congrArg (e.activity a * ·)
    apply congrArg Matrix.det
    ext i k
    exact (printedPreparedBareField_chargePacket D hj q k (e.sites i) t).symm

private theorem bareCellPacket_at_site (D : InfraredShellData) {j : ℕ}
    (hj : 1 ≤ j) (b : Packet j) (α : Fin 4) (x : Position) :
    (preparedParentCellPacket D b α).value (jetShellSite x) =
      packetAt b (chartCellSite α x - chartCellSite α 0) := by
  let γ := chartFirstMajorana (infraredLabelFlavor α)
  have hγ : chartMajoranaInverseEntry γ α = 1 / 2 := by
    fin_cases α <;> norm_num [γ, chartFirstMajorana, infraredLabelFlavor,
      chartMajoranaInverseEntry, chartMajoranaEntry]
  have h := preparedParentChargePacket_at_lowValue D hj b γ α x
  rw [preparedParentChargePacket_at, hγ] at h
  exact (mul_left_cancel₀ (by norm_num : (1 / 2 : ℂ) ≠ 0) h).symm

private theorem chartConstantSiteVector_norm_le (x : Position) (α : Fin 4) :
    ‖chartConstantSiteVector x α‖ ≤ 1 := by
  unfold chartConstantSiteVector
  split
  · unfold chartCellWeight
    exact (norm_constantSiteVector_eq_one _ _).le
  · simp

private theorem bareTranslatedPacket_summable {j n : ℕ} (q : Probe j (n + 1))
    (y : Fin (n + 1) → Position) :
    Summable (fun t : Position => ‖∏ i,
      chartConstantSiteVector (t + y i) (q.color i) *
        packetAt (q.packet i) (t + y i - chartCellSite (q.color i) 0)‖) := by
  let f (i : Fin (n + 1)) (t : Position) :=
    ‖packetAt (q.packet i) (t + (y i - chartCellSite (q.color i) 0))‖
  have hf (i) : Summable (f i) := by
    let shift : Position ≃ Position := Equiv.addRight (y i - chartCellSite (q.color i) 0)
    change Summable ((fun x : Position => ‖packetAt (q.packet i) x‖) ∘ shift)
    exact shift.summable_iff.mpr (packetAt_summable_norm (q.packet i))
  let C (i : Fin (n + 1)) := ∑' t, f i t
  have hb (i t) : f i t ≤ C i := (hf i).le_tsum t (fun _ _ => norm_nonneg _)
  refine ((hf 0).mul_right (∏ i : Fin n, C i.succ)).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun t => ?_
  rw [norm_prod, Fin.prod_univ_succ]
  have hpt (i : Fin (n + 1)) :
      ‖chartConstantSiteVector (t + y i) (q.color i) *
          packetAt (q.packet i) (t + y i - chartCellSite (q.color i) 0)‖ ≤ f i t := by
    rw [norm_mul, show t + y i - chartCellSite (q.color i) 0 =
      t + (y i - chartCellSite (q.color i) 0) by abel]
    exact mul_le_of_le_one_left (norm_nonneg _) (chartConstantSiteVector_norm_le _ _)
  exact mul_le_mul (hpt 0)
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => (hpt i.succ).trans (hb _ _)))
    (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (norm_nonneg _)

private theorem barePermutation_tsum {j n : ℕ} (D : InfraredShellData) (hj : 1 ≤ j)
    (q : Probe j (n + 1)) (y : Fin (n + 1) → Position) :
    let b (i : Fin (n + 1)) (u : Position) :=
      chartCellWeight (q.color i) u *
        (preparedParentCellPacket D (q.packet i) (q.color i)).value (jetShellSite u)
    let F (t : Position) := ∏ i, chartConstantSiteVector (t + y i) (q.color i) *
      packetAt (q.packet i) (t + y i - chartCellSite (q.color i) 0)
    let G (x : Fin (n + 1) → Position) :=
      (∑' t : Position, if ∀ i, t + y i = chartCellSite (q.color i) (x i) then
        (1 : ℂ) else 0) * ∏ i, b i (x i)
    (∑' x, G x) = (∑' t, F t) ∧ Summable (fun x => ‖G x‖) := by
  classical
  intro b F G
  let toCell (t : Position) (i : Fin (n + 1)) := chartSiteCell (t + y i)
  have hsite (t : Function.support F) (i : Fin (n + 1)) :
      chartCellSite (q.color i) (toCell t.val i) = t.val + y i := by
    apply chartCellSite_siteCell
    by_contra hn
    have hz : chartConstantSiteVector (t.val + y i) (q.color i) = 0 :=
      ite_eq_right hn
    apply t.property
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz, zero_mul])
  let mapCell (t : Function.support F) := toCell t.val
  have hinj : Function.Injective mapCell := by
    intro v w h
    apply Subtype.ext
    have h0 := congrArg (chartCellSite (q.color 0)) (congrFun h 0)
    change chartCellSite (q.color 0) (toCell v.val 0) =
      chartCellSite (q.color 0) (toCell w.val 0) at h0
    rw [hsite, hsite] at h0
    exact add_right_cancel h0
  have hprod (t : Position) (x : Fin (n + 1) → Position)
      (ht : ∀ i, t + y i = chartCellSite (q.color i) (x i)) :
      F t = ∏ i, b i (x i) := by
    apply Finset.prod_congr rfl
    intro i _
    rw [ht i, chartConstantSiteVector, ite_eq_left (chartCellSite_parity _ _),
      chartSiteCell_cellSite, ← bareCellPacket_at_site D hj]
  have hG (x : Fin (n + 1) → Position) (t : Position)
      (ht : ∀ i, t + y i = chartCellSite (q.color i) (x i)) : G x = F t := by
    change (∑' u : Position, if ∀ i, u + y i = chartCellSite (q.color i) (x i) then
      (1 : ℂ) else 0) * ∏ i, b i (x i) = F t
    rw [tsum_eq_single t, ite_eq_left ht, one_mul, hprod _ _ ht]
    intro u hu
    exact ite_eq_right (fun he => hu (add_right_cancel ((he 0).trans (ht 0).symm)))
  have hsupp : Function.support G ⊆ Set.range mapCell := by
    intro x hx
    have ht : ∃ t : Position, ∀ i, t + y i = chartCellSite (q.color i) (x i) := by
      by_contra hn
      apply hx
      have hall (u : Position) : ¬ ∀ i, u + y i = chartCellSite (q.color i) (x i) :=
        fun he => hn ⟨u, he⟩
      simp only [G, hall, ite_false, tsum_zero, zero_mul]
    obtain ⟨t, ht⟩ := ht
    refine ⟨⟨t, ?_⟩, funext fun i => ?_⟩
    · change F t ≠ 0
      rw [← hG x t ht]
      exact hx
    · change chartSiteCell (t + y i) = x i
      rw [ht i, chartSiteCell_cellSite]
  have hmap (t : Function.support F) : G (mapCell t) = F t.val :=
    hG _ _ (fun i => (hsite t i).symm)
  refine ⟨tsum_eq_tsum_of_ne_zero_bij mapCell hinj hsupp hmap, ?_⟩
  have H : Summable (fun t : Function.support F => ‖F t.val‖) :=
    (bareTranslatedPacket_summable q y).subtype (Function.support F)
  apply (hinj.summable_iff (fun x hx => ?_)).mp
  · simpa only [Function.comp_def, hmap] using H
  · rw [show G x = 0 from Function.notMem_support.mp (fun h => hx (hsupp h)), norm_zero]

/-- The all-slow part of the original unary bare address has the full
printed packet evaluation with the external factorial. The reindexing
uses physical translations of either parity and holds before localization. -/
theorem printedPreparedBareTerm_lowForm_eq_chargePacket (D : InfraredShellData)
    {j : ℕ} (hj : 1 ≤ j) (a : ℝ) (e : BareEndpoint) (he : Function.Injective e.sites)
    (q : Probe j (2 * (e.degree + 1))) :
    (printedPreparedBareTerm a e).lowForm (2 * e.degree) (preparedParentCellProbe D q) =
      printedPreparedFibreFactor (2 * (e.degree + 1)) *
        ∑ γ : Fin (2 * (e.degree + 1)) → Fin 4,
          torusPairing (preparedParentChargeProbe q γ)
            ((e.words a 0).symbol e.degree γ) := by
  classical
  let n := 2 * e.degree + 1
  let K := printedPreparedBareTerm a e
  let φ := preparedParentCellProbe D q
  let l (i : Fin (n + 1)) : JetLeg := (q.color i, JetMultiIndex.zero)
  have hlabel (u : Fin (n + 1) → JetLeg) (hu : u ≠ l) (x : Fin (n + 1) → Position) :
      K.value (n + 1) u x * (∏ i, φ.jetValue i (u i) (x i)) = 0 := by
    by_cases hjt : ∀ i, (u i).2 = JetMultiIndex.zero
    · have hc : ∃ i, q.color i ≠ (u i).1 := by
        by_contra! h
        exact hu (funext fun i => Prod.ext (h i).symm (hjt i))
      obtain ⟨i, hi⟩ := hc
      have hzero : φ.jetValue i (u i) (x i) = 0 := by
        change (((preparedParentCellPacket D
          (if q.color i = (u i).1 then q.packet i else _) _).jet _).value (jetShellSite _)) = 0
        rw [ite_eq_right hi]
        unfold preparedParentCellPacket
        rw [JetLowFunction.ofSmoothDensity_jet_value]
        · simp [preparedParentCellDensity, shellInverseFourierInterpolation]
        · simp [preparedParentCellDensity]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, mul_zero]
    · have hk : K.value (n + 1) u x = 0 := by
        change (if printedBareAddress _ = e then (chartCellBare a).value _ u x else 0) = 0
        simp [chartCellBare, hjt]
      rw [hk, zero_mul]
  have hpacket (i : Fin (n + 1)) (x : Position) :
      φ.jetValue i (l i) x =
        (preparedParentCellPacket D (q.packet i) (q.color i)).value (jetShellSite x) := by
    change (((preparedParentCellPacket D
      (if q.color i = q.color i then q.packet i else _) _).jet JetMultiIndex.zero).value
      (jetShellSite x)) = _
    rw [ite_eq_left rfl, JetLowFunction.jet_zero]
  rw [printedPrepared_lowForm_eq_orderedPacket]
  congr 1
  change (∑ u : Fin (n + 1) → JetLeg, ∑' x : Fin (n + 1) → Position,
    K.value (n + 1) u x * ∏ i, φ.jetValue i (u i) (x i)) = _
  rw [Finset.sum_eq_single l (fun u _ hu => by simp only [hlabel u hu, tsum_zero])
    (fun h => False.elim (h (Finset.mem_univ _)))]
  let V (i : Fin (n + 1)) (t : Position) :=
    chartCellWeight (q.color i) t *
      (preparedParentCellPacket D (q.packet i) (q.color i)).value (jetShellSite t)
  let M (t : Position) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.of fun i k => chartConstantSiteVector (t + e.sites i) (q.color k) *
      packetAt (q.packet k) (t + e.sites i - chartCellSite (q.color k) 0)
  let G (σ : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1) → Position) :=
    (∑' t : Position, if ∀ i, t + e.sites (σ i) = chartCellSite (q.color i) (x i) then
      (1 : ℂ) else 0) * ∏ i, V i (x i)
  let F (σ : Equiv.Perm (Fin (n + 1))) (t : Position) := ∏ i, M t (σ i) i
  have hsum (σ : Equiv.Perm (Fin (n + 1))) :
      (∑' x, G σ x) = (∑' t, F σ t) ∧ Summable (fun x => ‖G σ x‖) :=
    barePermutation_tsum D hj q (e.sites ∘ σ)
  have hval (x : Fin (n + 1) → Position) :
      K.value (n + 1) l x * (∏ i, φ.jetValue i (l i) (x i)) =
        e.activity a * ∑ σ, (Equiv.Perm.sign σ : ℂ) * G σ x := by
    rw [show K.value (n + 1) l x = _ from printedPreparedBareTerm_eq_translatedPermutations
      a e he q.color x]
    simp only [hpacket, G, V, Finset.prod_mul_distrib, mul_assoc]
    rw [Finset.sum_mul]
    simp only [mul_assoc]
    rfl
  have hGsum : (∑' x, ∑ σ, (Equiv.Perm.sign σ : ℂ) * G σ x) =
      ∑ σ, (Equiv.Perm.sign σ : ℂ) * ∑' t, F σ t := by
    rw [Summable.tsum_finsetSum (fun σ _ => (hsum σ).2.of_norm.mul_left (Equiv.Perm.sign σ : ℂ))]
    simp only [tsum_mul_left, fun σ => (hsum σ).1]
  have hFsum (σ : Equiv.Perm (Fin (n + 1))) :
      Summable (fun t => (Equiv.Perm.sign σ : ℂ) * F σ t) :=
    (bareTranslatedPacket_summable q (e.sites ∘ σ)).of_norm.mul_left _
  have hFt := Summable.tsum_finsetSum (fun σ (_ : σ ∈ Finset.univ) => hFsum σ)
  simp only [tsum_mul_left] at hFt
  simp only [hval, tsum_mul_left, hGsum, ← hFt]
  change e.activity a * (∑' t, ∑ σ, (Equiv.Perm.sign σ : ℂ) * F σ t) = _
  simp_rw [show ∀ t, (∑ σ, (Equiv.Perm.sign σ : ℂ) * F σ t) = (M t).det from
    fun t => (Matrix.det_apply' (M t)).symm, ← tsum_mul_left]
  exact ((printedPreparedBareEndpoint_chargePacket_hasSum D hj a e q).congr_fun
    (fun t => by simp only [M, add_comm t]; rfl)).tsum_eq

end TiltedIsing.Impl.Reference.GMT17Printed
