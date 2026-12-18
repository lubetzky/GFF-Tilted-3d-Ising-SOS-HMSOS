-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryInductionStep
public import TiltedIsing.Impl.RG.SelectedFiniteWindowFullRowsAtSuccessor
import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedContactWinding
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedFibreMass
import TiltedIsing.Impl.Reference.PositionTorusTrimMass
import TiltedIsing.Impl.Reference.PositionPlaneConnectedTrim
import TiltedIsing.Impl.Reference.PositionShellSectorReadout
import TiltedIsing.Impl.Reference.SquareChartSourceDegree
import all TiltedIsing.Impl.RG.SelectedReceiverAction

/-! # Signed grouped torus preparation from the weighted pretrim cuts -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- Finite effective pretrim mass gives the setwise grouped successor
and its Taylor and contact prices at prescribed ratios. -/
theorem stagedOrdinaryTorusStep_fibres_of_weightedPretrim_atRatio
    (D : AdaptedInfraredCutoffData) (B : ℝ) (hB : 0 < B) (j : ℕ) (z z' : ℂ) (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ)
    (u : ∀ q : SectorWord 0, VM q.1 0) :
    let T := packet7InitialRadius D/2*B
    let R := stagedScale j
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hB⟩
    letI : Fact (0 < R*T) := ⟨mul_pos (stagedScale_pos j) Fact.out⟩
    let hR := stagedScale_pos j
    letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) Fact.out⟩
    let ζ := 1+z'
    let a := ρ * Real.sqrt (‖ζ⁻¹‖/2)
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
    let f (p : I) := (K p).degree
    let dirs (p : I) := (K p).directions (fun i => selectedPlaneDirections ∘ (p.2.1 i).2)
    let tor (p : I) := finiteWindowGroupedOrdinaryCutAt
      (selectedTorusGeometryAtRatio D (z) j B) (finiteWindowOrdinaryAsPlaneWords u) p.2
    ζ ≠ 0 → nativeJetFamilyMass f T κ a R R dirs tor < ⊤ →
    let trim (p : I) := (K p).trim
      (fun i => selectedPlaneDirections ∘ (p.2.1 i).2) (nativePositionSourceDegree_le 0)
    let G := nativePositionTrimGeometryT T R hR
    let labels := nativePositionLocalWordLabels
    let S := NativePositionTrimFamilyLabel trim ⊕ NativePositionLocalLabel 0
    let degree : S → ℕ := Sum.elim (fun p => f p.1) (labels.degree 0)
    let colors : ∀ p : S, Fin (degree p) → Bool × Bool
      | .inl p => (K p.1).colors
      | .inr p => labels.colors 0 p
    let d : ∀ p : S, Fin (degree p) → List (Fin 2)
      | .inl p => (trim p.1).directions p.2
      | .inr p => labels.directions 0 p
    let C (l : NativePositionLocalLabel 0) (p : I) :=
      nativePositionContactAmplitude (trim p) G (K p).colors ζ (tor p) l
    let atom (l : NativePositionLocalLabel 0) := (∑' p, C l p) - finiteWindowKineticContacts (z') 0 l
    let row : ∀ p : S, VM (degree p) 0
      | .inl p => nativePositionTrimFamily trim G ζ tor p
      | .inr l => VectorMeasure.dirac 0 (atom l)
    let hd : ∀ (p : S) (l : Fin (degree p)), (d p l).length ≤ 2 := fun p l => by
      rcases p with ⟨p,t⟩ | p
      · exact receiverCap (trim p) (fun k => selectedPlaneDirections_length_le_two
          ((p.2.1 ((K p).pick (.inr (.inr k))).1).2 ((K p).pick (.inr (.inr k))).2)) t l
      · exact nativePositionLocalWordLabels_directions_length_le_two 0 p l
    let tag (p : S) : SectorWord 0 :=
      ⟨degree p, (fun l => (colors p l, receiverJet (d p l) (hd p l))), Fin.elim0⟩
    let M := nativeJetFamilyMass (fun p => (tag p).1) T κ ρ (R/2) (R/2)
      (fun p => selectedPlaneDirections ∘ (tag p).2.1) row
    (∀ l, Summable (C l)) ∧
    (∑' p : NativePositionTrimFamilyLabel trim,
      nativeJetMass T κ ρ (R/2) (R/2) (d (.inl p)) (row (.inl p))) < ⊤ ∧
    (∑' p : NativePositionLocalLabel 0,
      nativeJetMass T κ ρ (R/2) (R/2) (d (.inr p)) (row (.inr p))) < ⊤ ∧
    M < ⊤ ∧
    ∃ u', StagedOrdinaryTorusStepAtRatio D B hB j z z' u u' ∧
      nativeJetFamilyMass (fun q : SectorWord 0 => q.1) T κ ρ (R/2) (R/2)
        (fun q => selectedPlaneDirections ∘ q.2.1) u' ≤ M := by
  classical
  intro T R hR ζ a I K f dirs tor hζ hTor trim G labels S degree colors d C atom row hd tag M
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hB⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR Fact.out⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) Fact.out⟩
  have hPos (p : S) : 0 < (tag p).1 :=
    Sum.rec (fun p => (K p.1).degree_pos) (labels.positive 0) p
  have hOrder (p : S) :
      ordinaryJetOrder (selectedPlaneDirections ∘ (tag p).2.1) = ordinaryJetOrder (d p) :=
    Finset.sum_congr rfl fun l _ =>
      (List.perm_iff_count.mpr (receiverJet_counts (colors p l) (d p l) (hd p l))).length_eq
  have ha : 0 < a := mul_pos hρ (Real.sqrt_pos.mpr (half_pos (norm_pos_iff.mpr (inv_ne_zero hζ))))
  have hContact (l) : Summable (C l) := by
    have hZero : nativeJetPlaneFamilyMass f (κ+1) a R R dirs (0 : ∀ p, VM (f p) 0) < ⊤ := by
      simp [nativeJetPlaneFamilyMass]
    have h := ordinaryContactSeries_winding_le_of_engineeringMass f (fun p => (K p).degree_even)
      (fun p => (K p).degree_pos) (fun p => (K p).colors) dirs trim T R κ (κ+1) ρ hR hκ
      (by linarith) hρ ζ hζ tor 0 hTor (by simpa only [sub_zero] using hTor) hZero l
    exact h.1.of_norm
  have hFin (p : I) : IsFiniteMeasure (tor p).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ a R R hκ.le ha hR
      (K p).degree_pos (dirs p) (tor p) ((ENNReal.le_tsum p).trans_lt hTor)
  have hEngineering : nativeJetFamilyMass f T κ ρ (R/2) R dirs
      (fun p => ζ⁻¹^(f p/2) • tor p) ≤ 4 * nativeJetFamilyMass f T κ a R R dirs tor := by
    unfold nativeJetFamilyMass
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro p
    rw [nativeJetMass_smul_eq]
    let α := ρ^(f p) * (Real.sqrt (R/2))^(f p) * (R/2)^(ordinaryJetOrder (dirs p)+0) / (R/2)^2
    let β := a^(f p) * (Real.sqrt R)^(f p) * R^(ordinaryJetOrder (dirs p)+0) / R^2
    let γ := ‖ζ⁻¹‖^(f p/2)
    have hWeight : α*γ ≤ 4*β := by
      refine (nativePositionPretrim_weight_le (f p) 0 (ordinaryJetOrder (dirs p))
        (K p).degree_even ρ R hρ.le hR ζ⁻¹).trans_eq ?_
      simp only [β,pow_zero, mul_one, mul_pow, a]
      ring
    have hWeight' : ENNReal.ofReal γ * ENNReal.ofReal α ≤ 4 * ENNReal.ofReal β := by
      rw [← ENNReal.ofReal_mul (by dsimp only [γ]; positivity), ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),mul_comm γ α]
      exact ENNReal.ofReal_le_ofReal hWeight
    let V := ∫⁻ (x : (Fin (f p) ⊕ Fin 0) → ℝ × ℝ),
      referenceUV_torusSteinerWeight (R*T) κ (fun i => R • x i) ∂(tor p).variation
    change ‖ζ⁻¹^(f p/2)‖ₑ * (ENNReal.ofReal α * V) ≤ 4 * (ENNReal.ofReal β * V)
    rw [← ofReal_norm, norm_pow, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul' hWeight' le_rfl
  have hTrim := nativePositionTrimFamily_torus_mass_le trim (fun p => (K p).degree_pos)
    T κ ρ R hR hκ hρ.le ζ tor hFin
  have hBranch : (∑' p : NativePositionTrimFamilyLabel trim,
      nativeJetMass T κ ρ (R/2) (R/2) (d (.inl p)) (row (.inl p))) < ⊤ :=
    (hTrim.trans (mul_le_mul' le_rfl hEngineering)).trans_lt (by finiteness)
  have hAtom : (∑' p : NativePositionLocalLabel 0,
      nativeJetMass T κ ρ (R/2) (R/2) (d (.inr p)) (row (.inr p))) < ⊤ := by
    rw [tsum_fintype]
    apply ENNReal.sum_lt_top.mpr
    intro p _
    let : Nonempty (Fin (labels.degree 0 p) ⊕ Fin 0) := ⟨.inl ⟨0,labels.positive 0 p⟩⟩
    change nativeJetMass T κ ρ (R/2) (R/2) (labels.directions 0 p) (VectorMeasure.dirac 0 (atom p)) < ⊤
    rw [nativeJetMass_dirac_contact (by infer_instance)]
    finiteness
  have hMass : nativeJetFamilyMass degree T κ ρ (R/2) (R/2) d row < ⊤ := by
    unfold nativeJetFamilyMass
    rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
    exact ENNReal.add_lt_top.mpr ⟨hBranch,hAtom⟩
  obtain ⟨u',hFibre,hU'⟩ := finiteWindowPreparedFibreMass_of_gradedRows T κ ρ (R/2) (R/2)
    hκ.le hρ (half_pos hR) tag hPos d row hOrder hMass
  have he : M = nativeJetFamilyMass degree T κ ρ (R/2) (R/2) d row := by
    unfold M nativeJetFamilyMass nativeJetMass
    exact tsum_congr fun p => by rw [hOrder]
  refine ⟨hContact,hBranch,hAtom,he.trans_lt hMass,u',hFibre,?_⟩
  exact hU'.trans_eq he.symm

/-- Finite effective pretrim mass constructs the next grouped torus
table. It supplies the convergent signed contact series and the full
Taylor fibres at the given evaluation period. -/
theorem stagedOrdinaryAuxiliaryStep_and_fullRead_of_weightedPretrim
    (w : Window) (g B : ℝ) (hB : 0 < B) (j : ℕ) (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ)
    (u : ∀ q : SectorWord 0, VM q.1 0) :
    let T := packet7InitialRadius w.D/2*B
    let R := stagedScale j
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) hB⟩
    letI : Fact (0 < R*T) := ⟨mul_pos (stagedScale_pos j) Fact.out⟩
    let ζ := 1+zAt w g (j+1)
    let a := ρ * Real.sqrt (‖ζ⁻¹‖/2)
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
    let f (p : I) := (K p).degree
    let dirs (p : I) := (K p).directions (fun i => selectedPlaneDirections ∘ (p.2.1 i).2)
    let tor (p : I) := finiteWindowGroupedOrdinaryCutAt
      (selectedTorusGeometryAtRatio w.D (zAt w g j) j B) (finiteWindowOrdinaryAsPlaneWords u) p.2
    ζ ≠ 0 → nativeJetFamilyMass f T κ a R R dirs tor < ⊤ →
    let trim (p : I) := (K p).trim
      (fun i => selectedPlaneDirections ∘ (p.2.1 i).2) (nativePositionSourceDegree_le 0)
    (∀ l, Summable (fun p => nativePositionContactAmplitude (trim p)
      (nativePositionTrimGeometryT T R (stagedScale_pos j)) (K p).colors ζ (tor p) l)) ∧
      (∃ u', StagedOrdinaryAuxiliaryStep w g B hB j u u') ∧
      (B = w.L → 1 ≤ w.L →
        let c := packet7InitialRadius w.D
        let P := packet7C3Parameters w.D
        let z := zAt w g j
        let X := gmt20NativeShellInput P c w.L z (ordinary w g j w.L)
        let X' := gmt20NativeShellInput P c w.L (zAt w g (j+1)) (ordinary w g (j+1) w.L)
        let read (v : ∀ q : SectorWord 0, VM q.1 0) (k : Finset (Fin (4*irDim c w.L)))
            (p : SelectedScalarInputWord) :=
          (basis _).coord k (finiteWindowTransferWord w (Prod.fst ∘ p.2)
            (selectedPlaneDirections ∘ p.2) Fin.elim0 (v ⟨p.1.val,p.2,Fin.elim0⟩))
        (∀ p : SelectedScalarInputWord, IsFiniteMeasure (u ⟨p.1.val,p.2,Fin.elim0⟩).variation) →
        (∀ k, HasSum (read u k) ((basis _).coord k X)) →
        scalarPart (ordinary w g j w.L) = 0 →
        Summable (fun n => ‖scalarPart (stepLogCoefficient (P.shellCovariance c w.L j z) (substitute X) n)‖) →
        ∀ u', StagedOrdinaryAuxiliaryStep w g B hB j u u' →
          (∀ p : SelectedScalarInputWord, IsFiniteMeasure (u' ⟨p.1.val,p.2,Fin.elim0⟩).variation) ∧
          (∀ k, HasSum (read u' k) ((basis _).coord k X')) ∧
          scalarPart (ordinary w g (j+1) w.L) = 0) := by
  classical
  intro T R ζ a I K f dirs tor hζ hTor trim
  have hR : 0 < R := stagedScale_pos j
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) hB⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR Fact.out⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) Fact.out⟩
  let G := nativePositionTrimGeometryT T R hR
  let labels := nativePositionLocalWordLabels
  let S := NativePositionTrimFamilyLabel trim ⊕ NativePositionLocalLabel 0
  let degree : S → ℕ := Sum.elim (fun p => f p.1) (labels.degree 0)
  let colors : ∀ p : S, Fin (degree p) → Bool × Bool
    | .inl p => (K p.1).colors
    | .inr p => labels.colors 0 p
  let d : ∀ p : S, Fin (degree p) → List (Fin 2)
    | .inl p => (trim p.1).directions p.2
    | .inr p => labels.directions 0 p
  let C (l : NativePositionLocalLabel 0) (p : I) :=
    nativePositionContactAmplitude (trim p) G (K p).colors ζ (tor p) l
  let atom (l : NativePositionLocalLabel 0) := (∑' p, C l p) - finiteWindowKineticContacts (zAt w g (j+1)) 0 l
  let row : ∀ p : S, VM (degree p) 0
    | .inl p => nativePositionTrimFamily trim G ζ tor p
    | .inr l => VectorMeasure.dirac 0 (atom l)
  let hd : ∀ (p : S) (l : Fin (degree p)), (d p l).length ≤ 2 := fun p l => by
    rcases p with ⟨p,t⟩ | p
    · exact receiverCap (trim p) (fun k => selectedPlaneDirections_length_le_two
        ((p.2.1 ((K p).pick (.inr (.inr k))).1).2 ((K p).pick (.inr (.inr k))).2)) t l
    · exact nativePositionLocalWordLabels_directions_length_le_two 0 p l
  let tag (p : S) : SectorWord 0 :=
    ⟨degree p, (fun l => (colors p l, receiverJet (d p l) (hd p l))), Fin.elim0⟩
  have ha : 0 < a := mul_pos hρ (Real.sqrt_pos.mpr (half_pos (norm_pos_iff.mpr (inv_ne_zero hζ))))
  obtain ⟨hContact,hBranch,hAtom,_,u',hFibre,_⟩ :=
    stagedOrdinaryTorusStep_fibres_of_weightedPretrim_atRatio w.D B hB j
      (zAt w g j) (zAt w g (j+1)) κ ρ hκ hρ u hζ hTor
  refine ⟨hContact,⟨u',hFibre⟩,?_⟩
  intro hBL hL c P z X X' read hFinite hRead hScalar hLog v hV
  subst B
  obtain ⟨uNext,_,hFinNext,hRows,hReadNext,_,hScalarNext⟩ :=
    rowsAt_full_succ_with_fibres_of_cutMass_and_contacts w hL g j κ 0 ρ a le_rfl hρ.le hκ hρ ha
      (finiteWindowOrdinaryAsPlaneWords u) hFinite _ _ hBranch hAtom hRead hScalar hLog hTor le_rfl le_rfl
  have hEq (q : SectorWord 0) : uNext q = v q := by
    ext E hE
    unfold StagedOrdinaryAuxiliaryStep at hV
    exact (hRows q E hE).unique (hV q E hE)
  have hv : uNext = v := funext hEq
  exact hv ▸ ⟨hFinNext,hReadNext,hScalarNext⟩

/-- Finite pretrim activity suffices to construct the signed fibres and
to sum the individual Taylor contact reads. -/
theorem stagedOrdinaryAuxiliaryStep_exists_of_weightedPretrim
    (w : Window) (g B : ℝ) (hB : 0 < B) (j : ℕ) (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ)
    (u : ∀ q : SectorWord 0, VM q.1 0) :
    let T := packet7InitialRadius w.D/2*B
    let R := stagedScale j
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) hB⟩
    letI : Fact (0 < R*T) := ⟨mul_pos (stagedScale_pos j) Fact.out⟩
    let ζ := 1+zAt w g (j+1)
    let a := ρ * Real.sqrt (‖ζ⁻¹‖/2)
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
    let f (p : I) := (K p).degree
    let dirs (p : I) := (K p).directions (fun i => selectedPlaneDirections ∘ (p.2.1 i).2)
    let tor (p : I) := finiteWindowGroupedOrdinaryCutAt
      (selectedTorusGeometryAtRatio w.D (zAt w g j) j B) (finiteWindowOrdinaryAsPlaneWords u) p.2
    ζ ≠ 0 → nativeJetFamilyMass f T κ a R R dirs tor < ⊤ →
    let trim (p : I) := (K p).trim
      (fun i => selectedPlaneDirections ∘ (p.2.1 i).2) (nativePositionSourceDegree_le 0)
    (∀ l, Summable (fun p => nativePositionContactAmplitude (trim p)
      (nativePositionTrimGeometryT T R (stagedScale_pos j)) (K p).colors ζ (tor p) l)) ∧
      ∃ u', StagedOrdinaryAuxiliaryStep w g B hB j u u' := by
  intro T R ζ a I K f dirs tor hζ hTor trim
  obtain ⟨hContact,hFibre,_⟩ := stagedOrdinaryAuxiliaryStep_and_fullRead_of_weightedPretrim
    w g B hB j κ ρ hκ hρ u hζ hTor
  exact ⟨hContact,hFibre⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
