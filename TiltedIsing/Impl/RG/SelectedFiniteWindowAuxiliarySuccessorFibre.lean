-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryGroupedTrim
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryTranslation
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPricedTrimFibre
import TiltedIsing.Impl.RG.SelectedFiniteWindowRestoredContactBudget
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMassRead
import TiltedIsing.Impl.Reference.PositionTorusWickTupleReadout
import all TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinarySuccessorFibre
import all TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedReceiving

import TiltedIsing.Impl.RG.DressedReferenceParity
import TiltedIsing.Impl.RG.FiniteWindowTelescopeAlgebra
import all TiltedIsing.Impl.Reference.ReceivingParity

/-! # The priced auxiliary successor on its actual receiving mask -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open PlaneContract

private theorem auxiliaryCutReadIngredients_of_mass
    {I : Type*} (w : Window) (κ a R : ℝ) (hκ : 0 < κ) (ha : 0 < a)
    (hR : 0 < R) (hR₁ : R ≤ 1) (z : ℂ)
    [Fact (0 < packet7InitialRadius w.D/2*w.L)]
    [Fact (0 < R*(packet7InitialRadius w.D/2*w.L))]
    [Fact (0 < (R/2)*(packet7InitialRadius w.D/2*w.L))]
    (f : I → ℕ) (hf : ∀ k, 0 < f k)
    (dirs : ∀ k, Fin (f k) → List (Fin 2)) (hd : ∀ k i, (dirs k i).length ≤ 2)
    (β : ∀ k, Fin (f k) → Bool × Bool) (trim : ∀ k, NativePositionTrim (f k) 0 (dirs k))
    (U : ∀ k, VM (f k) 0) :
    let T := packet7InitialRadius w.D/2*w.L
    let G := nativePositionTrimGeometryT T R hR
    nativeJetFamilyMass f T κ a R R dirs U < ⊤ →
    (∀ k, (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(U k).variation) < ⊤) ∧
    (∀ k t, IsFiniteMeasure ((trim k).measure G (U k) t).variation) ∧
    (∀ l : NativePositionLocalLabel 0, Summable (fun k =>
      nativePositionContactAmplitude (trim k) G (β k) (1+z) (U k) l)) ∧
    (∀ u, u.Nonempty → Summable (fun k =>
      (basis _).coord u (finiteWindowTransferWord w (β k) (dirs k) Fin.elim0 (U k)))) := by
  intro T G hMass
  have hEach (k : I) : nativeJetMass T κ a R R (dirs k) (U k) < ⊤ :=
    (ENNReal.le_tsum k).trans_lt hMass
  letI (k : I) : IsFiniteMeasure (U k).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ a R R hκ.le ha hR (hf k) (dirs k) (U k) (hEach k)
  have hWeight (k : I) :
      (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(U k).variation) < ⊤ := by
    have h := hEach k
    unfold nativeJetMass at h
    exact ENNReal.lt_top_of_mul_ne_top_right h.ne (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  refine ⟨hWeight, fun k t => (trim k).measure_isFiniteMeasure_T t (hf k) T κ R hR hκ (U k) (hWeight k),
    ?_, ?_⟩
  · have h := nativePositionRestoredContactBatch_weighted_half_le 0 f dirs trim β U
      T κ a R hR hR₁ hκ ha z hMass
    exact fun l => (h.1 l).of_norm
  · intro u hu
    obtain ⟨E,hE,h⟩ := finiteWindowTransferWord_coord_envelope_of_mass w f κ a R R
      hκ.le ha hR u hu β dirs hd U hMass
    exact (tsum_enorm_ne_top_iff_summable_norm.mp
      ((ENNReal.tsum_le_tsum (h Fin.elim0)).trans_lt hE).ne).of_norm

private theorem groupedOrdinaryCoord_hasSum_of_test
    {I : Type*} [Countable I] (w : Window) (j : ℕ) (κ ρ R : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hR : 0 < R)
    [Fact (0 < R*(packet7InitialRadius w.D/2*w.L))]
    (p : I → SelectedScalarInputWord) (row : ∀ k, VM (p k).1.val 0)
    (v : ∀ y : SectorWord 0, VM y.1 0) (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L)))
    (z : ℂ) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let Q := nativeReceivingLowModeProjection c w.L j
    let label (y : SelectedScalarInputWord) : SectorWord 0 := ⟨y.1.val,y.2,Fin.elim0⟩
    let test (y : SectorWord 0) (μ : VM y.1 0) :=
      (basis _).coord u (Q (finiteWindowTransferWord w (Prod.fst ∘ y.2.1)
        (selectedPlaneDirections ∘ y.2.1) Fin.elim0 μ))
    let mass := nativeJetFamilyMass (fun k => (p k).1.val) T κ ρ R R
      (fun k => selectedPlaneDirections ∘ (p k).2) row
    mass < ⊤ →
    (∀ y F, MeasurableSet F → HasSum (fun k : (label ∘ p) ⁻¹' {y} =>
      (cast (congrArg (fun q : SectorWord 0 => VM q.1 0)
        (show label (p k.val) = y from k.property)) (row k.val)) F) (v y F)) →
    nativeJetFamilyMass (fun y : SectorWord 0 => y.1) T κ ρ R R
      (fun y => selectedPlaneDirections ∘ y.2.1) v ≤ mass →
    (Summable (fun k => test (label (p k)) (row k)) →
      (∑' k, test (label (p k)) (row k)) = z) →
    HasSum (fun y => test (label y) (v (label y))) z := by
  intro c T Q label test mass hOutMass hSigned hMass hValue
  obtain ⟨hGroup,hSummable⟩ := finiteWindowGroupedTransfer_hasSum_of_mass w j κ ρ R R
    hκ hρ hR (label ∘ p) (fun k => (p k).1.property.2) row v Fin.elim0 u hOutMass hMass hSigned
  have hSum := hValue hSummable.of_norm
  exact groupedReceiving_hasSum_on_vertexIndex Fin.elim0 p row v hSigned test
    (fun y => by unfold test; rw [finiteWindowTransferWord_zero]; simp) z (hSum ▸ hGroup)

/-- A grouped torus successor reads the prepared algebra obtained at the prescribed ratios. -/
theorem finiteWindowOrdinarySuccessorRead_of_setwise_atRatio
    (w : Window) (B : ℝ) (hB : 0 < B) (j : ℕ) (z z' : ℂ)
    (X : Alg (irDim (packet7InitialRadius w.D) B))
    (κ ρ a₀ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) (ha₀ : 0 < a₀)
    (U : SelectedPlaneWords)
    (hU : ∀ y : SelectedScalarInputWord, IsFiniteMeasure (U y.1.val 0 y.2 Fin.elim0).variation) :
    let c := packet7InitialRadius w.D
    let T := c/2*B
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) hB
    letI : Fact (0 < T) := ⟨hT⟩
    letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
    let aux : Window := ⟨w.D,B,hB,w.M⟩
    let P := packet7C3Parameters w.D
    let ζ := 1+z'
    let Z := logNormalized (partialWick (P.shellCovariance c B j z) (expTrunc (substitute X)))
    let X' := gmt20NativeShellInput P c B z' Z
    let Q := nativeReceivingLowModeProjection c B j
    let Q' := nativeReceivingLowModeProjection c B (j+1)
    let b := basis (irDim c B)
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (k : I) := finiteWindowGroupedCut k.2.1 k.2.2
    let d (k : I) := (K k).directions (fun i => selectedPlaneDirections ∘ (k.2.1 i).2)
    let ν (k : I) := finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio w.D z j B) U k.2
    let trim (k : I) := (K k).trim (fun i => selectedPlaneDirections ∘ (k.2.1 i).2)
      (nativePositionSourceDegree_le 0)
    let G := nativePositionTrimGeometryT T R hR
    let contact (l : NativePositionLocalLabel 0) (k : I) :=
      nativePositionContactAmplitude (trim k) G (K k).colors ζ (ν k) l
    let A (l : NativePositionLocalLabel 0) := (∑' k, contact l k) - finiteWindowKineticContacts z' 0 l
    let labels := nativePositionLocalWordLabels
    let S := NativePositionTrimFamilyLabel trim ⊕ NativePositionLocalLabel 0
    let f : S → ℕ := Sum.elim (fun k => (K k.1).degree) (labels.degree 0)
    let colors : ∀ k : S, Fin (f k) → Bool × Bool
      | .inl k => (K k.1).colors
      | .inr l => labels.colors 0 l
    let dirs : ∀ k : S, Fin (f k) → List (Fin 2)
      | .inl k => (trim k.1).directions k.2
      | .inr l => labels.directions 0 l
    let hd (k : S) (l : Fin (f k)) : (dirs k l).length ≤ 2 := by
      rcases k with ⟨k,t⟩ | k
      · exact receiverCap (trim k) (fun i => selectedPlaneDirections_length_le_two
          ((k.2.1 ((K k).pick (.inr (.inr i))).1).2 ((K k).pick (.inr (.inr i))).2)) t l
      · exact nativePositionLocalWordLabels_directions_length_le_two 0 k l
    let word (k : S) : SelectedScalarInputWord :=
      ⟨⟨f k, Sum.rec (fun k => (K k.1).degree_even) (labels.even 0) k,
        Sum.rec (fun k => (K k.1).degree_pos) (labels.positive 0) k⟩,
        fun l => (colors k l, receiverJet (dirs k l) (hd k l))⟩
    let p (k : S) : SectorWord 0 := ⟨(word k).1.val,(word k).2,Fin.elim0⟩
    let row : ∀ k, VM (f k) 0
      | .inl k => nativePositionTrimFamily trim G ζ ν k
      | .inr l => VectorMeasure.dirac 0 (A l)
    (∀ u, HasSum (fun y : SelectedScalarInputWord => b.coord u (Q
      (finiteWindowTransferWord aux (Prod.fst ∘ y.2) (selectedPlaneDirections ∘ y.2)
        Fin.elim0 (U y.1.val 0 y.2 Fin.elim0)))) (b.coord u (Q X))) →
    scalarPart (substitute X) = 0 →
    parityMap _ (splitAlg (substitute X)) = splitAlg (substitute X) →
    Summable (fun n => ‖scalarPart (stepLogCoefficient (P.shellCovariance c B j z) (substitute X) n)‖) →
    nativeJetFamilyMass (fun k => (K k).degree) T κ a₀ R R d ν < ⊤ →
    let mass := nativeJetFamilyMass (fun k => (p k).1) T κ ρ (R/2) (R/2)
      (fun k => selectedPlaneDirections ∘ (p k).2.1) row
    mass < ⊤ →
    ∀ v : ∀ y : SectorWord 0, VM y.1 0,
      (∀ y F, MeasurableSet F → HasSum (fun k : p ⁻¹' {y} =>
        (cast (congrArg (fun q : SectorWord 0 => VM q.1 0)
          (show p k.val = y from k.property)) (row k.val)) F) (v y F)) →
      nativeJetFamilyMass (fun y : SectorWord 0 => y.1) T κ ρ (R/2) (R/2)
        (fun y => selectedPlaneDirections ∘ y.2.1) v ≤ mass →
      ∀ u, u.Nonempty → (∀ M, b.coord u (Q' M) = b.coord u M) →
      (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c B T x l) = 1) →
      HasSum (fun y : SelectedScalarInputWord => b.coord u (Q'
        (finiteWindowTransferWord aux (Prod.fst ∘ y.2) (selectedPlaneDirections ∘ y.2)
          Fin.elim0 (v ⟨y.1.val,y.2,Fin.elim0⟩)))) (b.coord u (Q' X')) := by
  classical
  intro c T R hR hT aux P ζ Z X' Q Q' b I K d ν trim G contact A labels S f colors dirs hd word p row
    hRead hScalar hEven hLog hRaw mass hOutMass v hSigned hMass u hu hMask hNeutral
  let : Fact (0 < T) := ⟨hT⟩
  let : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  let : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  have hPerm (k : S) (l : Fin (f k)) :
      (selectedPlaneDirections ((word k).2 l)).Perm (dirs k l) :=
    List.perm_iff_count.mpr (receiverJet_counts _ _ _)
  apply groupedOrdinaryCoord_hasSum_of_test aux (j+1) κ ρ (R/2) hκ.le hρ (half_pos hR)
    word row v u (b.coord u (Q' X')) hOutMass hSigned hMass
  intro hAbsRows
  let test (y : SectorWord 0) (M : VM y.1 0) :=
    b.coord u (Q' (finiteWindowTransferWord aux (Prod.fst ∘ y.2.1)
      (selectedPlaneDirections ∘ y.2.1) Fin.elim0 M))
  have hTests (k : S) : test (p k) (row k) =
      b.coord u (finiteWindowTransferWord aux (colors k) (dirs k) Fin.elim0 (row k)) := by
    unfold test
    rw [hMask]
    exact congrArg (b.coord u)
      (finiteWindowTransferWord_eq_of_directionPerm aux (colors k) _ _ (hPerm k) Fin.elim0 (row k))
  have hR₁ : R ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  have hDirs (k : I) (i : Fin (K k).degree) : (d k i).length ≤ 2 :=
    selectedPlaneDirections_length_le_two
      ((k.2.1 ((K k).pick (.inr (.inr i))).1).2 ((K k).pick (.inr (.inr i))).2)
  obtain ⟨hCuts,hBranches,hContacts,hAbs⟩ := auxiliaryCutReadIngredients_of_mass
    aux κ a₀ R hκ ha₀ hR hR₁ z' (fun k => (K k).degree) (fun k => (K k).degree_pos)
    d hDirs (fun k => (K k).colors) trim ν hRaw
  have hZeroTransfer : (Fin.elim0 : Fin 0 → ℤ × ℤ) = fun _ => 0 := Subsingleton.elim _ _
  obtain ⟨_,hActual⟩ := finiteWindowOrdinaryTrim_coord_eq_of_groupedIncoming_atRatio
    w B hB j z z' X κ hκ U hU u hu hNeutral hMask hRead hScalar hEven hLog hCuts hBranches hContacts
      (by simpa only [hZeroTransfer, finiteWindowTransferWord_zeroTransfer_eq_paired] using hAbs u hu)
  have hc : 0 < c := by
    have hh := packet7InitialRadius_half_pos w.D
    change 0 < c/2 at hh
    linarith
  have hMask₀ (M : Alg (irDim c B)) : b.coord u (Q M) = b.coord u M := by
    rw [← hMask (Q M)]
    change b.coord u (nativeReceivingLowModeProjection c B (j+1)
      (nativeReceivingLowModeProjection c B j M)) = _
    rw [nativeReceivingLowModeProjection_succ_apply c B hc j, hMask]
  let a : ℂ := (Real.sqrt ((c/2)^3 * P.sqrtDisc) : ℂ)⁻¹
  let F (k : I) (t : (trim k).Branch) := b.coord u
    (Q (nativeSuccessorPairedJetWord c B T a (K k).colors ((trim k).directions t)
      (row (.inl ⟨k,t⟩))))
  let H (l : NativePositionLocalLabel 0) :=
    (T : ℂ)^2 * nativeOrdinaryLabelledRetainedRead c B T a (b.coord u)
      (labels.colors 0 l) (fun k => (labels.directions 0 l k).map ![(1,0),(0,1)]) 0 * A l
  have hBranch (k : I) (t : (trim k).Branch) :
      test (p (.inl ⟨k,t⟩)) (row (.inl ⟨k,t⟩)) = F k t := by
    rw [hTests]
    change b.coord u (finiteWindowTransferWord aux (K k).colors ((trim k).directions t)
      Fin.elim0 (row (.inl ⟨k,t⟩))) = F k t
    rw [hZeroTransfer, finiteWindowTransferWord_zeroTransfer_eq_paired]
    exact (hMask₀ _).symm
  have hLocal (l : NativePositionLocalLabel 0) :
      test (p (.inr l)) (row (.inr l)) = H l := by
    have hN : ∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c B T x l) =
        ∏ i : Fin 0, finiteWindowTransferCharacter T x (Fin.elim0 i) := by simpa using hNeutral
    refine (hTests (.inr l)).trans (Eq.trans
      (finiteWindowTransferWord_coord_dirac_zero aux
        (labels.colors 0 l) (labels.directions 0 l) Fin.elim0 (A l) u hN) ?_)
    exact (mul_assoc _ _ _).symm
  exact (ordinarySuccessor_rows_tsum _ hAbsRows F H hBranch hLocal).trans hActual

/-- A conserving auxiliary coordinate reads the same signed Taylor
branches and restored contacts used for the outgoing word price. The
evaluation period changes the cut measures, while the word and price
indices retain the physical window's incoming and outgoing ratios. -/
theorem finiteWindowAuxiliaryOrdinarySuccessorRead_of_setwise
    (w : Window) (g B : ℝ) (hB : 0 < B) (j : ℕ)
    (κ ρ a₀ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) (ha₀ : 0 < a₀)
    (U : SelectedPlaneWords)
    (hU : ∀ y : SelectedScalarInputWord, IsFiniteMeasure (U y.1.val 0 y.2 Fin.elim0).variation) :
    let c := packet7InitialRadius w.D
    let T := c/2*B
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) hB
    letI : Fact (0 < T) := ⟨hT⟩
    letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
    let aux : Window := ⟨w.D,B,hB,w.M⟩
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    let z' := zAt w g (j+1)
    let ζ := 1+z'
    let X := gmt20NativeShellInput P c B z (ordinary w g j B)
    let X' := gmt20NativeShellInput P c B z' (ordinary w g (j+1) B)
    let Q := nativeReceivingLowModeProjection c B j
    let Q' := nativeReceivingLowModeProjection c B (j+1)
    let b := basis (irDim c B)
    let C := P.shellCovariance c B j z
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (k : I) := finiteWindowGroupedCut k.2.1 k.2.2
    let d (k : I) := (K k).directions (fun i => selectedPlaneDirections ∘ (k.2.1 i).2)
    let ν (k : I) := finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio w.D z j B) U k.2
    let trim (k : I) := (K k).trim (fun i => selectedPlaneDirections ∘ (k.2.1 i).2)
      (nativePositionSourceDegree_le 0)
    let G := nativePositionTrimGeometryT T R hR
    let contact (l : NativePositionLocalLabel 0) (k : I) :=
      nativePositionContactAmplitude (trim k) G (K k).colors ζ (ν k) l
    let A (l : NativePositionLocalLabel 0) := (∑' k, contact l k) - finiteWindowKineticContacts z' 0 l
    let labels := nativePositionLocalWordLabels
    let S := NativePositionTrimFamilyLabel trim ⊕ NativePositionLocalLabel 0
    let f : S → ℕ := Sum.elim (fun k => (K k.1).degree) (labels.degree 0)
    let colors : ∀ k : S, Fin (f k) → Bool × Bool
      | .inl k => (K k.1).colors
      | .inr l => labels.colors 0 l
    let dirs : ∀ k : S, Fin (f k) → List (Fin 2)
      | .inl k => (trim k.1).directions k.2
      | .inr l => labels.directions 0 l
    let hd (k : S) (l : Fin (f k)) : (dirs k l).length ≤ 2 := by
      rcases k with ⟨k,t⟩ | k
      · exact receiverCap (trim k) (fun i => selectedPlaneDirections_length_le_two
          ((k.2.1 ((K k).pick (.inr (.inr i))).1).2 ((K k).pick (.inr (.inr i))).2)) t l
      · exact nativePositionLocalWordLabels_directions_length_le_two 0 k l
    let word (k : S) : SelectedScalarInputWord :=
      ⟨⟨f k, Sum.rec (fun k => (K k.1).degree_even) (labels.even 0) k,
        Sum.rec (fun k => (K k.1).degree_pos) (labels.positive 0) k⟩,
        fun l => (colors k l, receiverJet (dirs k l) (hd k l))⟩
    let p (k : S) : SectorWord 0 := ⟨(word k).1.val,(word k).2,Fin.elim0⟩
    let row : ∀ k, VM (f k) 0
      | .inl k => nativePositionTrimFamily trim G ζ ν k
      | .inr l => VectorMeasure.dirac 0 (A l)
    (∀ u, HasSum (fun y : SelectedScalarInputWord => b.coord u (Q
      (finiteWindowTransferWord aux (Prod.fst ∘ y.2) (selectedPlaneDirections ∘ y.2)
        Fin.elim0 (U y.1.val 0 y.2 Fin.elim0)))) (b.coord u (Q X))) →
    scalarPart (ordinary w g j B) = 0 →
    Summable (fun n => ‖scalarPart (stepLogCoefficient C (substitute X) n)‖) →
    nativeJetFamilyMass (fun k => (K k).degree) T κ a₀ R R d ν < ⊤ →
    let mass := nativeJetFamilyMass (fun k => (p k).1) T κ ρ (R/2) (R/2)
      (fun k => selectedPlaneDirections ∘ (p k).2.1) row
    mass < ⊤ →
    ∀ v : ∀ y : SectorWord 0, VM y.1 0,
      (∀ y F, MeasurableSet F → HasSum (fun k : p ⁻¹' {y} =>
        (cast (congrArg (fun q : SectorWord 0 => VM q.1 0)
          (show p k.val = y from k.property)) (row k.val)) F) (v y F)) →
      nativeJetFamilyMass (fun y : SectorWord 0 => y.1) T κ ρ (R/2) (R/2)
        (fun y => selectedPlaneDirections ∘ y.2.1) v ≤ mass →
      ∀ u, u.Nonempty → (∀ M, b.coord u (Q' M) = b.coord u M) →
      (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c B T x l) = 1) →
      HasSum (fun y : SelectedScalarInputWord => b.coord u (Q'
        (finiteWindowTransferWord aux (Prod.fst ∘ y.2) (selectedPlaneDirections ∘ y.2)
          Fin.elim0 (v ⟨y.1.val,y.2,Fin.elim0⟩)))) (b.coord u (Q' X')) := by
  intro c T R hR hT aux P z z' ζ X X' Q Q' b C I K d ν trim G contact A labels S f colors dirs hd word p row
    hRead hScalar hLog
  have hX : scalarPart (substitute X) = 0 := by
    rw [scalarPart_substitute]
    exact gmt20NativeShellInput_scalarPart_eq_zero_of_scalarPart_eq_zero P c B z _ hScalar
  have hEven : parityMap _ (splitAlg (substitute X)) = splitAlg (substitute X) := by
    have h := packet9ReferenceSubstitute_even
      (packet9ReferenceShellInput_even w.D B z (finiteWindowOrdinary_even w g B j))
    change parityMap _ (substitute X) = substitute X at h
    unfold splitAlg
    rw [Packet7R1.parityMap_exteriorMap, h]
  exact finiteWindowOrdinarySuccessorRead_of_setwise_atRatio w B hB j z z' X κ ρ a₀
    hκ hρ ha₀ U hU hRead hX hEven hLog

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
