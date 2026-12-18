-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedCap
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedPlaneFibreMass
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedAtomicFibre
import all TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneBudgetStep
import all TiltedIsing.Impl.RG.SelectedFiniteWindowStagedWindingInput
import all TiltedIsing.Impl.RG.SelectedReceiverAction

/-! # Signed grouping with shared restored ordinary atoms -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG.Packet3 Packet7R1

/-- Given finite weighted Taylor rows, form the next grouped table using
the supplied common restored contact atoms. The relevant words are atomic. -/
theorem finiteWindowStagedPlaneSuccessor_of_commonAtoms_and_rowMass
    (D : AdaptedInfraredCutoffData) (z ζ : ℂ) (j : ℕ) (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (U : SelectedPlaneWords) (a : NativePositionLocalLabel 0 → ℂ) (A : ℝ≥0∞) (hA : A < ⊤) :
    let R := stagedScale j
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
    let trim (p : I) := (K p).trim
      (fun i => selectedPlaneDirections ∘ (p.2.1 i).2) (nativePositionSourceDegree_le 0)
    let Y (p : I) := finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z) U p.2
    let labels := nativePositionLocalWordLabels
    let S := NativePositionTrimFamilyLabel trim ⊕ NativePositionLocalLabel 0
    let f : S → ℕ := Sum.elim (fun p => (K p.1).degree) (labels.degree 0)
    let colors : ∀ p : S, Fin (f p) → Bool × Bool
      | .inl p => (K p.1).colors
      | .inr l => labels.colors 0 l
    let d : ∀ p : S, Fin (f p) → List (Fin 2)
      | .inl p => (trim p.1).directions p.2
      | .inr l => labels.directions 0 l
    let hd : ∀ (p : S) (l : Fin (f p)), (d p l).length ≤ 2 := fun p l => by
      rcases p with ⟨p,t⟩ | p
      · exact receiverCap (trim p) (fun k => selectedPlaneDirections_length_le_two
          ((p.2.1 ((K p).pick (.inr (.inr k))).1).2 ((K p).pick (.inr (.inr k))).2)) t l
      · exact nativePositionLocalWordLabels_directions_length_le_two 0 p l
    let p (a : S) : SectorWord 0 :=
      ⟨f a, (fun l => (colors a l, receiverJet (d a l) (hd a l))), Fin.elim0⟩
    let row : ∀ a : S, VM (f a) 0
      | .inl b => nativePositionTrimFamily trim nativePositionTrimGeometryP ζ Y b
      | .inr l => VectorMeasure.dirac 0 (a l)
    nativeJetPlaneFamilyMass f κ ρ (R/2) (R/2) d row ≤ A →
    ∃ v : ∀ q : SectorWord 0, VM q.1 0,
      StagedOrdinaryGroupedPlaneStep D z ζ j U a v ∧
      (∀ q, q.1 = 0 → v q = 0) ∧
      nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) κ ρ (stagedScale (j+1)) (stagedScale (j+1))
        (fun q => selectedPlaneDirections ∘ q.2.1) v ≤ A ∧
      ∀ q, ¬ 3 ≤ q.1/2 + ordinaryJetOrder (selectedPlaneDirections ∘ q.2.1) →
        v q = VectorMeasure.dirac 0 (v q univ) := by
  classical
  intro R I K trim Y labels S f colors d hd p row hMass
  have hp (a : S) : 0 < (p a).1 :=
    Sum.rec (fun b => (K b.1).degree_pos) (labels.positive 0) a
  have hOrder (a : S) : ordinaryJetOrder (selectedPlaneDirections ∘ (p a).2.1) =
      ordinaryJetOrder (d a) :=
    Finset.sum_congr rfl fun k _ =>
      (List.perm_iff_count.mpr (receiverJet_counts (colors a k) (d a k) (hd a k))).length_eq
  obtain ⟨v,hRead,hBound⟩ := finiteWindowPreparedPlaneFibreMass_of_gradedRows (m := 0)
    κ ρ (R/2) hκ hρ (half_pos (stagedScale_pos j)) p hp d row hOrder (hMass.trans_lt hA)
  refine ⟨v,hRead,?_,?_,?_⟩
  · intro q hq
    ext E hE
    let : IsEmpty (p ⁻¹' {q}) := ⟨fun a => (hp a.val).ne'
      ((congrArg Sigma.fst (show p a.val = q from a.property)).trans hq)⟩
    simpa only [tsum_empty, zero_apply] using (hRead q E hE).tsum_eq.symm
  · simpa only [stagedScale_succ] using hBound.trans hMass
  · intro q hq
    refine finiteWindowPreparedFibre_eq_atom_of_atomicRows _ (v q) ?_ (hRead q)
    rintro ⟨a,ha⟩
    have htag : p a = q := ha
    subst q
    cases a with
    | inl b =>
      exfalso
      have hirr := (trim b.1).irrelevant b.2
      apply hq
      rw [hOrder]
      change 3 ≤ (K b.1).degree/2 + ordinaryJetOrder ((trim b.1).directions b.2)
      simpa only [Fin.val_zero, Nat.add_zero] using hirr
    | inr l => exact ⟨_, rfl⟩

/-- For a relevant receiving word the Taylor branches contribute no
rows. Its two signed regroupings therefore agree when the restored atoms
agree. -/
theorem StagedOrdinaryGroupedPlaneStep.relevant_eq_of_commonAtoms
    (D : AdaptedInfraredCutoffData) (z ζ : ℂ) (j : ℕ) (U V : SelectedPlaneWords)
    (a : NativePositionLocalLabel 0 → ℂ)
    (u v : ∀ q : SectorWord 0, VM q.1 0)
    (hu : StagedOrdinaryGroupedPlaneStep D z ζ j U a u)
    (hv : StagedOrdinaryGroupedPlaneStep D z ζ j V a v) :
    ∀ q : SectorWord 0,
      ¬ 3 ≤ q.1/2 + ordinaryJetOrder (selectedPlaneDirections ∘ q.2.1) → u q = v q := by
  classical
  let I := Σ r, FiniteWindowGroupedCutIndex r
  let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
  let trim (p : I) := (K p).trim
    (fun i => selectedPlaneDirections ∘ (p.2.1 i).2) (nativePositionSourceDegree_le 0)
  let labels := nativePositionLocalWordLabels
  let S := NativePositionTrimFamilyLabel trim ⊕ NativePositionLocalLabel 0
  let f : S → ℕ := Sum.elim (fun p => (K p.1).degree) (labels.degree 0)
  let colors : ∀ p : S, Fin (f p) → Bool × Bool
    | .inl p => (K p.1).colors
    | .inr l => labels.colors 0 l
  let d : ∀ p : S, Fin (f p) → List (Fin 2)
    | .inl p => (trim p.1).directions p.2
    | .inr l => labels.directions 0 l
  let hd : ∀ (p : S) (l : Fin (f p)), (d p l).length ≤ 2 := fun p l => by
    rcases p with ⟨p,t⟩ | p
    · exact receiverCap (trim p) (fun k => selectedPlaneDirections_length_le_two
        ((p.2.1 ((K p).pick (.inr (.inr k))).1).2 ((K p).pick (.inr (.inr k))).2)) t l
    · exact nativePositionLocalWordLabels_directions_length_le_two 0 p l
  let p (a : S) : SectorWord 0 :=
    ⟨f a, (fun l => (colors a l, receiverJet (d a l) (hd a l))), Fin.elim0⟩
  intro q hq
  apply VectorMeasure.ext
  intro E hE
  refine ((hu q E hE).congr_fun ?_).unique (hv q E hE)
  intro b
  obtain ⟨b,hb⟩ := b
  cases b with
  | inl b =>
    exfalso
    apply hq
    rw [← hb]
    have hOrder : ordinaryJetOrder (selectedPlaneDirections ∘ (p (.inl b)).2.1) =
        ordinaryJetOrder (d (.inl b)) :=
      Finset.sum_congr rfl fun l _ =>
        (List.perm_iff_count.mpr (receiverJet_counts (colors (.inl b) l) (d (.inl b) l)
          (hd (.inl b) l))).length_eq
    rw [hOrder]
    change 3 ≤ (K b.1).degree/2 + ordinaryJetOrder ((trim b.1).directions b.2)
    simpa only [Fin.val_zero, Nat.add_zero] using (trim b.1).irrelevant b.2
  | inr l => rfl

/-- Either grouped plane trajectory pays the same Taylor bound when it
uses the common restored atoms. The compensated seed uses its first-step
carry estimate, and the subsequent carries use the atomic bound. -/
theorem finiteWindowStagedPlaneRows_mass_le_of_sharedAtoms
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, ∃ C : ℝ≥0∞, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ C < ⊤ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (z z' : ℂ) (j : ℕ) (κ ρ : ℝ)
      (v : ∀ q : SectorWord 0, VM q.1 0) (A : NativePositionLocalLabel 0 → ℂ) (x : ℝ≥0∞),
      let D := packet7C3SelectedChart P i
      let R := stagedScale j
      let ζ := 1+z'
      let U := finiteWindowOrdinaryAsPlaneWords v
      let t := ENNReal.ofReal (2*(B/Γ))
      let weight (l : NativePositionLocalLabel 0) :=
        ENNReal.ofReal (nativeJetContactWeight 0 ρ (R/2) (nativePositionLocalWordLabels.directions 0 l))
      let mass (k : ℕ) (u : ∀ q : SectorWord 0, VM q.1 0) :=
        nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) κ ρ
          (stagedScale k) (stagedScale k) (fun q => selectedPlaneDirections ∘ q.2.1) u
      let Ctrim := 32 * ENNReal.ofReal (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2)
      let Ccarry := if j = 0 then Ctrim else (51/100 : ℝ≥0∞)
      let cap := Ccarry*x +
        (32 * ENNReal.ofReal (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2)) *
          (ENNReal.ofReal (16*Γ/ρ^2)*x + C*t*(2*x)^2) +
        ∑ l, weight l * ‖A l‖ₑ
      let I := Σ r, FiniteWindowGroupedCutIndex r
      let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
      let trim (p : I) := (K p).trim
        (fun i => selectedPlaneDirections ∘ (p.2.1 i).2) (nativePositionSourceDegree_le 0)
      let Y (p : I) := finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z) U p.2
      let labels := nativePositionLocalWordLabels
      let S := NativePositionTrimFamilyLabel trim ⊕ NativePositionLocalLabel 0
      let f : S → ℕ := Sum.elim (fun p => (K p.1).degree) (labels.degree 0)
      let d : ∀ p : S, Fin (f p) → List (Fin 2)
        | .inl p => (trim p.1).directions p.2
        | .inr l => labels.directions 0 l
      let row : ∀ p : S, VM (f p) 0
        | .inl p => nativePositionTrimFamily trim nativePositionTrimGeometryP ζ Y p
        | .inr l => VectorMeasure.dirac 0 (A l)
      0 < κ → κ ≤ κ₀ → 16 * Real.sqrt Γ ≤ ρ → ‖z‖ < 1/4 →
      ζ ≠ 0 → ‖ζ⁻¹‖ ≤ 201/200 → x < ⊤ → mass j v ≤ x → t*(2*x) ≤ (2 : ℝ≥0∞)⁻¹ →
      (0 < j → ∀ q, ¬ 3 ≤ q.1/2 + ordinaryJetOrder (selectedPlaneDirections ∘ q.2.1) →
          ∃ c, v q = VectorMeasure.dirac 0 c) →
      nativeJetPlaneFamilyMass f κ ρ (R/2) (R/2) d row ≤ cap := by
  classical
  obtain ⟨B,Γ,κ₀,C,hB,hΓ,hκ₀,hC,hTrim⟩ := finiteWindowGroupedContractedPlaneTrim_mass_le_of_wordPrice P
  refine ⟨B,Γ,κ₀,C,hB,hΓ,hκ₀,hC,?_⟩
  intro i z z' j κ ρ v A x D R ζ U t weight mass Ctrim Ccarry cap I K trim Y labels S f d row
    hκ hκ₀ hρΓ hz hζ hInv hx hv hSmall hAtom
  have hρ : 0 < ρ := (mul_pos (by norm_num : (0 : ℝ) < 16)
    (Real.sqrt_pos.mpr (zero_lt_one.trans_le hΓ))).trans_le hρΓ
  obtain ⟨hWords,hActivity⟩ := ordinaryPlaneWordMass_activity_le κ ρ hρ j v x hx hv
  have hFin (p : SelectedScalarInputWord) : IsFiniteMeasure (U p.1.val 0 p.2 Fin.elim0).variation := by
    let : Nonempty (Slots p.1.val 0) := ⟨.inl ⟨0,p.1.property.2⟩⟩
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono (fun y => referencePlanar_steinerWeight_one_le κ hκ.le (R • y))).trans_lt
      (hWords ⟨p.1.val,0,p.2,Fin.elim0⟩)
  have hPrice : (∑' p : SelectedScalarInputWord, nativePositionPlaneLabelMass κ ρ R
      (selectedPlaneDirections ∘ p.2) (U p.1.val 0 p.2 Fin.elim0)) ≤ x := by
    let e (p : SelectedScalarInputWord) : SectorWord 0 := ⟨p.1.val,p.2,Fin.elim0⟩
    have he : Function.Injective e := by
      rintro ⟨⟨n,hn⟩,p⟩ ⟨⟨m,hm⟩,q⟩ h
      have : n = m := congrArg Sigma.fst h
      subst m
      have : p = q := congrArg Prod.fst (Sigma.mk.inj_iff.mp h).2.eq
      subst q
      rfl
    exact (ENNReal.tsum_comp_le_tsum_of_injective he
      (fun p : SectorWord 0 => nativePositionPlaneLabelMass κ ρ R
        (selectedPlaneDirections ∘ p.2.1) (v p))).trans hv
  have hCarry :
      (∑' p : {p : FiniteWindowGroupedCutIndex 0 // (finiteWindowGroupedCut p.1 p.2).pairs = 0},
        ∑' b : (trim ⟨0,p.val⟩).Branch,
        nativePositionPlaneLabelMass κ ρ (R/2) ((trim ⟨0,p.val⟩).directions b)
          (nativePositionTrimFamily trim nativePositionTrimGeometryP ζ Y ⟨⟨0,p.val⟩,b⟩)) ≤ Ccarry*x := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have h := finiteWindowGroupedOrdinaryPlaneSeedCarry_mass_le D z ζ κ ρ hκ hρ.le
        hInv U hFin
      dsimp only at h
      rw [nativeJetPlaneFamilyMass, ENNReal.tsum_sigma'] at h
      have hScale : stagedScale 0 = 1 := by simp [stagedScale]
      simp only [R, hScale] at hPrice
      simp only [Ccarry, Ctrim, ite_true, R, hScale, nativePositionPlaneLabelMass]
      exact h.trans (mul_le_mul' le_rfl hPrice)
    · have h := finiteWindowGroupedOrdinaryPlaneCarry_mass_le_of_atomicContacts D z ζ j κ ρ R
        hκ.le hρ.le (stagedScale_pos j) hInv U hFin (fun q => hAtom hj ⟨q.1.val,q.2,Fin.elim0⟩)
      dsimp only at h
      rw [nativeJetPlaneFamilyMass, ENNReal.tsum_sigma'] at h
      simp only [Ccarry, ite_eq_right hj.ne']
      refine (Eq.le ?_).trans (h.trans (mul_le_mul' le_rfl hPrice))
      exact tsum_congr fun p => tsum_congr fun b => rfl
  have hContract := hTrim i z ζ j κ ρ hκ hκ₀ hρΓ hz hζ hInv U (ordinaryPlaneWordMass κ j v)
    hWords (fun _ p k => (ordinaryPlaneWordMass_allocated κ j v p k).symm.le)
    ((mul_le_mul' le_rfl (mul_le_mul' le_rfl hActivity)).trans hSmall)
  rw [nativeJetPlaneFamilyMass, Summable.tsum_sum ENNReal.summable ENNReal.summable]
  refine add_le_add ?_ ?_
  · rw [ENNReal.tsum_sigma']
    rw [tsum_stagedTrimCuts]
    apply add_le_add
    · refine (Eq.le ?_).trans hCarry
      exact tsum_congr fun p => tsum_congr fun b => rfl
    · have hBound :
        (32 * ENNReal.ofReal (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2)) *
          (ENNReal.ofReal (16*Γ/ρ^2)*(∑' q, envelopeActivity ρ 1 j (ordinaryPlaneWordMass κ j v) q) +
            C*t*(2*(∑' q, envelopeActivity ρ 1 j (ordinaryPlaneWordMass κ j v) q))^2) ≤
        (32 * ENNReal.ofReal (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2)) *
          (ENNReal.ofReal (16*Γ/ρ^2)*x + C*t*(2*x)^2) := by
        gcongr
      dsimp only at hContract
      rw [nativeJetPlaneFamilyMass, ENNReal.tsum_sigma'] at hContract
      refine (Eq.le ?_).trans (hContract.trans hBound)
      exact tsum_congr fun p => tsum_congr fun b => rfl
  · exact (nativePositionContactAtoms_plane_mass_eq nativePositionLocalWordLabels
      (fun m => if hm : m = 0 then hm.symm ▸ A else fun _ => 0) 0 κ ρ (R/2)).le

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
