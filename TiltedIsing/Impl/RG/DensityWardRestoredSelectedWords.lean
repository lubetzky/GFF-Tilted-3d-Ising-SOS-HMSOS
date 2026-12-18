-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardRestoredGroupedEnvelope
public import TiltedIsing.Impl.RG.DensityWardRestoredSharedCountable
public import TiltedIsing.Impl.RG.DensityWardRestoredSharedSeed
import all TiltedIsing.Impl.RG.SelectedReceiverAction
import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedReceiving
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferBranchLabel
import Mathlib.Tactic

/-! # Grouped reads of the actual shared Ward history -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Filter MeasureTheory Metric Set TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters WardMerger
open TiltedIsing.Impl.Grassmann TwoBlock
open scoped ENNReal Topology

/-- Group the actual centered ordinary and sampled marked rows at each
depth. The same signed word fibres carry the masked reads and the
volume convergence, with an absolute envelope for both sides. -/
theorem selectedWardRestoredSharedWords_of_centered_and_sampledSeeds_withBudget
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (hsupport : 0 < support)
    (hPrinted : GMT17Printed.GMT17Proposition10Input)
    (hVacCap : s.val ≤ (selectedNativeReceivingVacua_of_proposition10 support hsupport hPrinted).choose)
    (hRate : Packet7R0QuarticIncrementRate (packet7C3SelectedChart P))
    (dᵣ : ℝ) (hdᵣ : 0 < dᵣ)
    (hRatio : ∀ i g, ‖g‖ < dᵣ → ∀ j, ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/201)
    (ρMin κCap activity : ℝ) (hκCap : 0 < κCap) (hActivity : 0 < activity) :
    ∃ d κ ρ : ℝ, 0 < d ∧ 0 < κ ∧ 0 < ρ ∧ ρMin ≤ ρ ∧ κ ≤ κCap ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) g, g ∈ ball (0 : ℂ) d →
      ∀ (w : ℤˣ) (j : ℕ), let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T (L : ℝ) := c/2*L
      let R := ((2 : ℝ)^j)⁻¹
      let a (n k : ℤ × ℤ) := if k = n then ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0
      ∃ E : Fin 2 → SelectedScalarInputWord → ℝ≥0∞, (∀ m, (∑' p, E m p) < ⊤) ∧
        (∑' p, E 0 p) ≤ ENNReal.ofReal activity ∧
        ∀ m : Fin 2, ∃ (u : ℝ → ∀ p : SectorWord m.val, VM p.1 m.val)
          (v : ∀ p : SectorWord m.val, VM p.1 m.val),
        let dirs (p : SectorWord m.val) := selectedPlaneDirections ∘ p.2.1
        nativeJetPlaneFamilyMass (fun p : SectorWord m.val => p.1) κ ρ R R dirs v < ⊤ ∧
        Tendsto (fun L => nativeJetFamilyMassAt (fun p : SectorWord m.val => p.1) (T L) κ ρ R R
          dirs (u L - v)) atTop (𝓝 0) ∧
        ∀ᶠ L in atTop, ∀ (hL : 0 < L), let Q := nativeReceivingLowModeProjection c L j
          let _ : Fact (0 < R*T L) := ⟨mul_pos (by positivity)
            (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
          (∀ p : SelectedScalarInputWord, let q : SectorWord m.val := ⟨p.1.val, p.2, fun _ => 0⟩
            nativeJetMass (T L) κ ρ R R (dirs q) (u L q) ≤ E m p ∧
            nativeJetMass (T L) κ ρ R R (dirs q) (v q) ≤ E m p) ∧
          ∀ (n : ℤ × ℤ) z, let read (p : SelectedScalarInputWord) :=
            (basis _).coord z (Q (finiteWindowTransferWord ⟨D,L,hL,0⟩ (Prod.fst ∘ p.2)
              (selectedPlaneDirections ∘ p.2) (fun _ => n) (u L ⟨p.1.val, p.2, fun _ => 0⟩)))
          let A n := packet7C3WardAbsorbedMarks D g L w w (a n) (a (-n)) j
          HasSum read ((basis _).coord z (Q (if m = 0 then nativePositionTorusTrackTarget D g 1 0 j L 0
            else (A n).1))) ∧ (m = 1 → HasSum read ((basis _).coord z (Q (A (-n)).2.1))) := by
  classical
  let N : ℝ := 2*(Fintype.card SelectedPlaneLeg : ℝ)
  let : Nonempty SelectedPlaneLeg := ⟨((false, false), JetMultiIndex.zero)⟩
  have hCard : (1 : ℝ) ≤ Fintype.card SelectedPlaneLeg := by exact_mod_cast Fintype.card_pos
  have hN : 0 < N := by dsimp [N]; linarith
  obtain ⟨d, κ, κOrd, A, e, hd, hκ, _, hA, hFloor, he, hk, heCap, hTracks⟩ :=
    selectedWardRestoredSharedTrack_of_centered_and_sampledSeeds_withBudget P hsupport hPrinted hVacCap
      hRate dᵣ hdᵣ hRatio (N*ρMin) κCap (activity/4) hκCap (by positivity)
  let ρ := A/N
  have hρ : 0 < ρ := div_pos hA hN
  have hρA : ρ ≤ A := div_le_self hA.le (by dsimp [N]; linarith)
  have ha : N*ρ = A := by dsimp [ρ]; field_simp
  refine ⟨d, κ, ρ, hd, hκ, hρ, (le_div_iff₀ hN).mpr (by simpa only [mul_comm] using hFloor), hk, ?_⟩
  intro i g hg w j D c T R a
  obtain ⟨u, v, hOrd, hData⟩ := hTracks i
  obtain ⟨x, y, hCmp, hOrdCap, hReads⟩ := hData g hg w
  let ORD := nativePositionOrdinaryTrackSeedLabels
  let MRK : Σ I : Fin 2 → Type, NativePositionWordLabels I := ⟨_, nativeInitialColumnLabels (decide (w = 1))⟩
  let lab := (wardRestoredSharedLabels ORD MRK j).2
  let U L := wardRestoredSharedTorusTrack ORD MRK D g (u g) x j L
  let V := wardRestoredSharedPlaneTrack ORD MRK D g (v g) y j
  have hDirs (j : ℕ) : ∀ m l k,
      ((wardRestoredSharedLabels ORD MRK j).2.directions m l k).length ≤ 2 := by
    induction j with
    | zero => intro m; fin_cases m <;> exact fun l k => Nat.zero_le _
    | succ j ih =>
      intro m
      fin_cases m
      · exact nativePositionTrackLabels_directions_length_le_two ORD
          (fun _ _ _ => Nat.zero_le _) (j+1) 0
      · exact nativePositionShellWordLabels_directions_length_le_two
          (wardRestoredSharedLabels ORD MRK j).2 nativePositionLocalWordLabels
          ih nativePositionLocalWordLabels_directions_length_le_two 1
  let p (m : Fin 2) (l : (wardRestoredSharedLabels ORD MRK j).1 m) : SelectedScalarInputWord :=
    ⟨⟨lab.degree m l, lab.even m l, lab.positive m l⟩,
      fun k => (lab.colors m l k, receiverJet (lab.directions m l k) (hDirs j m l k))⟩
  let tag (m : Fin 2) (p : SelectedScalarInputWord) : SectorWord m.val :=
    ⟨p.1.val, p.2, fun _ => 0⟩
  let cap (m : Fin 2) := nativeJetPlaneFamilyMass (lab.degree m) κ A R R (lab.directions m) (V m)
  let δ (m : Fin 2) := if m = 0 then ENNReal.ofReal e else 1
  have hδ (m : Fin 2) : 0 < δ m := by
    fin_cases m <;> simp [δ, he]
  have hδFin (m : Fin 2) : δ m < ⊤ := by
    fin_cases m <;> simp [δ]
  choose E hE hGroup using fun m : Fin 2 =>
    wardRestoredGroupedEnvelope_of_rawComparison m.val (fun _ => 0) ρ hρ (cap m) (δ m)
      (hCmp j m).1 (hδ m) (hδFin m)
  have heBound : (∑' p, E 0 p) ≤ ENNReal.ofReal activity := by
    refine (hE 0).trans ?_
    calc
      2*(cap 0 + δ 0) ≤ 2*(ENNReal.ofReal e + ENNReal.ofReal e) :=
        mul_le_mul' le_rfl (add_le_add (hOrdCap j) (by simp [δ]))
      _ = ENNReal.ofReal (4*e) := by
        rw [← ENNReal.ofReal_add he.le he.le, ← ENNReal.ofReal_ofNat,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring
      _ ≤ ENNReal.ofReal activity := ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨E, fun m => (hE m).trans_lt (ENNReal.mul_lt_top (by norm_num)
    (ENNReal.add_lt_top.mpr ⟨(hCmp j m).1, hδFin m⟩)), heBound, ?_⟩
  intro m
  let : Countable ((wardRestoredSharedLabels ORD MRK j).1 m) :=
    wardRestoredSharedLabels_countable (decide (w = 1)) j m
  have hT : ∀ᶠ L : ℝ in atTop, 0 < T L := (eventually_gt_atTop 0).mono
    fun _ hL => mul_pos (packet7InitialRadius_half_pos D) hL
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hPerm (l : (wardRestoredSharedLabels ORD MRK j).1 m) (k : Fin (lab.degree m l)) :
      (selectedPlaneDirections ((p m l).2 k)).Perm (lab.directions m l k) :=
    List.perm_iff_count.mpr (receiverJet_counts _ _ _)
  have hOrder (l : (wardRestoredSharedLabels ORD MRK j).1 m) :
      ordinaryJetOrder (selectedPlaneDirections ∘ (p m l).2) = ordinaryJetOrder (lab.directions m l) :=
    Finset.sum_congr rfl fun k _ => (hPerm l k).length_eq
  obtain ⟨uG, vG, _, hP, hF, hC, hBound⟩ := hGroup m (tag m ∘ p m)
    (lab.positive m) (lab.even m) T κ R hκ.le hR (lab.directions m) (fun L => U L m) (V m)
    hOrder hT (by rw [show (2*(Fintype.card SelectedPlaneLeg : ℝ))*ρ = A from ha]; exact le_rfl)
    (by rw [show (2*(Fintype.card SelectedPlaneLeg : ℝ))*ρ = A from ha]; exact (hCmp j m).2)
  have hPlane : nativeJetPlaneFamilyMass (fun p : SectorWord m.val => p.1) κ ρ R R
      (fun p => selectedPlaneDirections ∘ p.2.1) vG < ⊤ := by
    have hP' := hP
    rw [show (2*(Fintype.card SelectedPlaneLeg : ℝ))*ρ = A from ha] at hP'
    unfold nativeJetPlaneFamilyMass at hP' ⊢
    refine lt_of_le_of_lt ?_ (hP'.trans_lt (hCmp j m).1)
    apply ENNReal.tsum_le_tsum
    intro q
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    gcongr
  refine ⟨uG, vG, hPlane, hC, ?_⟩
  have hRawOrd := wardRestoredSharedTrack_ordinaryRead D g u hOrd hg MRK x j
  filter_upwards [hF, hBound, hRawOrd, hReads j] with L hF' hB hO hX
  intro hL Q _
  let window : Window := ⟨D,L,hL,0⟩
  have hRT : 0 < R*T L := mul_pos hR (mul_pos (packet7InitialRadius_half_pos D) hL)
  let : Fact (0 < R*T L) := ⟨hRT⟩
  refine ⟨fun p => hB p hRT, ?_⟩
  let X (q : Fin m.val → ℤ × ℤ) :=
    if h : m = 0 then nativePositionTorusTrackTarget D g 1 0 j L 0 else
      let n := q ⟨0, Nat.pos_of_ne_zero (fun hn => h (Fin.ext hn))⟩
      (packet7C3WardAbsorbedMarks D g L w w (a n) (a (-n)) j).1
  have hX' (n : ℤ × ℤ) : X (fun _ => n) =
      if m = 0 then nativePositionTorusTrackTarget D g 1 0 j L 0
      else (packet7C3WardAbsorbedMarks D g L w w (a n) (a (-n)) j).1 := by
    by_cases hm : m = 0
    · simp only [X, dite_eq_left hm, ite_eq_left hm]
    · simp only [X, dite_eq_right hm, ite_eq_right hm]
  have hCoord (q : Fin m.val → ℤ × ℤ) z :
      HasSum (fun l => (basis _).coord z (Q (finiteWindowTransferWord window
        (lab.colors m l) (lab.directions m l) q (U L m l)))) ((basis _).coord z (Q (X q))) := by
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · have hq : q = (Fin.elim0 : Fin 0 → ℤ × ℤ) := by
        funext k
        exact Fin.elim0 (show Fin 0 from k)
      rw [hq, show X Fin.elim0 = nativePositionTorusTrackTarget D g 1 0 j L 0 from
        dite_eq_left rfl]
      exact hO hL z
    · have hq : q = fun _ => q (show Fin 1 from 0) := by
        funext i
        congr 1
        exact Fin.eq_zero (show Fin 1 from i)
      rw [hq, hX']
      exact (hX hL (q (show Fin 1 from 0)) z).1
  have hCoord' (q : Fin m.val → ℤ × ℤ) z :
      HasSum (fun l => (basis _).coord z (Q (finiteWindowTransferWord window
        (Prod.fst ∘ (p m l).2) (selectedPlaneDirections ∘ (p m l).2) q (U L m l))))
        ((basis _).coord z (Q (X q))) :=
    (hCoord q z).congr_fun fun l => congrArg (fun x => (basis _).coord z (Q x))
      ((finiteWindowTransferWord_eq_of_directionPerm window (lab.colors m l)
        _ _ (hPerm l) q (U L m l)))
  have hFin : nativeJetFamilyMass (lab.degree m) (T L) κ A R R (lab.directions m) (U L m) < ⊤ := by
    have h := hF'.2.2
    rw [show (2*(Fintype.card SelectedPlaneLeg : ℝ))*ρ = A from ha, nativeJetFamilyMassAt,
      dite_eq_left hRT] at h
    exact h.trans_lt (ENNReal.add_lt_top.mpr ⟨(hCmp j m).1, hδFin m⟩)
  have hMass : nativeJetFamilyMass (lab.degree m) (T L) κ A R R
      (fun l => selectedPlaneDirections ∘ (p m l).2) (U L m) < ⊤ := by
    unfold nativeJetFamilyMass at hFin ⊢
    simpa only [nativeJetMass, hOrder] using hFin
  obtain ⟨table, _, hTable, hSums⟩ := finiteWindowGroupedReceiving_hasSum_of_transferRows
    window j κ A R R hκ.le hA hR (fun _ => 0) (p m) (U L m) X hMass hCoord'
  have hEq (q : SectorWord m.val) : table q = uG L q := by
    apply VectorMeasure.ext
    intro E hE
    exact (hTable q E hE).unique (hF'.1 q E hE)
  intro n z
  let A n := packet7C3WardAbsorbedMarks D g L w w (a n) (a (-n)) j
  have hLeft := hSums (fun _ => n) z
  simp only [hEq, hX'] at hLeft
  refine ⟨hLeft, ?_⟩
  intro hm
  have hRight : (basis _).coord z (Q (A n).1) = (basis _).coord z (Q (A (-n)).2.1) :=
    ((hX hL n z).1).unique (hX hL n z).2
  have hm' : m ≠ 0 := fun h => (by decide : (0 : Fin 2) ≠ 1) (h.symm.trans hm)
  rw [ite_eq_right hm'] at hLeft
  exact hRight ▸ hLeft

/-- Group the actual centered ordinary and sampled marked rows at each
depth. The same signed word fibres carry the masked reads and the
volume convergence, with an absolute envelope for both sides. -/
theorem selectedWardRestoredSharedWords_of_centered_and_sampledSeeds
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (hsupport : 0 < support)
    (hPrinted : GMT17Printed.GMT17Proposition10Input)
    (hVacCap : s.val ≤ (selectedNativeReceivingVacua_of_proposition10 support hsupport hPrinted).choose)
    (hRate : Packet7R0QuarticIncrementRate (packet7C3SelectedChart P))
    (dᵣ : ℝ) (hdᵣ : 0 < dᵣ)
    (hRatio : ∀ i g, ‖g‖ < dᵣ → ∀ j, ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/201)
    (ρMin : ℝ) :
    ∃ d κ ρ : ℝ, 0 < d ∧ 0 < κ ∧ 0 < ρ ∧ ρMin ≤ ρ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) g, g ∈ ball (0 : ℂ) d →
      ∀ (w : ℤˣ) (j : ℕ), let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T (L : ℝ) := c/2*L
      let R := ((2 : ℝ)^j)⁻¹
      let a (n k : ℤ × ℤ) := if k = n then ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0
      ∃ E : Fin 2 → SelectedScalarInputWord → ℝ≥0∞, (∀ m, (∑' p, E m p) < ⊤) ∧
        ∀ m : Fin 2, ∃ (u : ℝ → ∀ p : SectorWord m.val, VM p.1 m.val)
          (v : ∀ p : SectorWord m.val, VM p.1 m.val),
        let dirs (p : SectorWord m.val) := selectedPlaneDirections ∘ p.2.1
        nativeJetPlaneFamilyMass (fun p : SectorWord m.val => p.1) κ ρ R R dirs v < ⊤ ∧
        Tendsto (fun L => nativeJetFamilyMassAt (fun p : SectorWord m.val => p.1) (T L) κ ρ R R
          dirs (u L - v)) atTop (𝓝 0) ∧
        ∀ᶠ L in atTop, ∀ (hL : 0 < L), let Q := nativeReceivingLowModeProjection c L j
          let _ : Fact (0 < R*T L) := ⟨mul_pos (by positivity)
            (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
          (∀ p : SelectedScalarInputWord, let q : SectorWord m.val := ⟨p.1.val, p.2, fun _ => 0⟩
            nativeJetMass (T L) κ ρ R R (dirs q) (u L q) ≤ E m p ∧
            nativeJetMass (T L) κ ρ R R (dirs q) (v q) ≤ E m p) ∧
          ∀ (n : ℤ × ℤ) z, let read (p : SelectedScalarInputWord) :=
            (basis _).coord z (Q (finiteWindowTransferWord ⟨D,L,hL,0⟩ (Prod.fst ∘ p.2)
              (selectedPlaneDirections ∘ p.2) (fun _ => n) (u L ⟨p.1.val, p.2, fun _ => 0⟩)))
          let A n := packet7C3WardAbsorbedMarks D g L w w (a n) (a (-n)) j
          HasSum read ((basis _).coord z (Q (if m = 0 then nativePositionTorusTrackTarget D g 1 0 j L 0
            else (A n).1))) ∧ (m = 1 → HasSum read ((basis _).coord z (Q (A (-n)).2.1))) := by
  obtain ⟨d, κ, ρ, hd, hκ, hρ, hFloor, _, hRows⟩ :=
    selectedWardRestoredSharedWords_of_centered_and_sampledSeeds_withBudget P hsupport hPrinted
      hVacCap hRate dᵣ hdᵣ hRatio ρMin 1 1 zero_lt_one zero_lt_one
  refine ⟨d, κ, ρ, hd, hκ, hρ, hFloor, ?_⟩
  intro i g hg w j
  obtain ⟨E, hE, _, hWords⟩ := hRows i g hg w j
  exact ⟨E, hE, hWords⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
