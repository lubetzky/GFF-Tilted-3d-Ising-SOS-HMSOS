-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedOrdinaryTrim
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPricedTrimFibre
import all TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedReceiving
import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedTransfer
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferBranchLabel
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMarkedTrim
import all TiltedIsing.Impl.RG.SelectedReceiverAction
import TiltedIsing.Impl.Reference.PositionShellSectorReadout
import TiltedIsing.Impl.Reference.RecursiveShellReadout

/-! # The actual ordinary successor on its signed word fibres -/

public section

open MeasureTheory Set
open scoped ENNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open PlaneContract

private theorem ordinarySuccessor_rows_tsum
    {I C : Type*} {B : I → Type*} [Fintype C] [∀ i, Fintype (B i)]
    (F : (Σ i, B i) ⊕ C → ℂ) (hF : Summable F)
    (G : ∀ i, B i → ℂ) (H : C → ℂ)
    (hG : ∀ i b, F (.inl ⟨i,b⟩) = G i b) (hH : ∀ c, F (.inr c) = H c) :
    (∑' p, F p) = (∑' i, ∑ b, G i b) + ∑ c, H c := by
  let A (p : Σ i, B i) := F (.inl p)
  have hA : Summable A := hF.comp_injective Sum.inl_injective
  calc
    _ = (∑' p, A p) + ∑' c, F (.inr c) := hA.tsum_sum Summable.of_finite
    _ = _ := by
      rw [hA.tsum_sigma' (fun i => hA.sigma_factor i)]
      simp only [A, hG, hH, tsum_fintype]

/-- Group the ordinary prepared successor of one window using the
same signed Taylor branches and local amplitudes as its outgoing
coordinate formula. The local kinetic polynomial is subtracted once
in the restored contact amplitudes. -/
theorem finiteWindowGroupedOrdinarySuccessorWords_of_incoming
    (w : Window) (g : ℝ) (j : ℕ) (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ)
    (U : SelectedPlaneWords) (J : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hV : ∀ f β, Even f → 0 < f → IsFiniteMeasure (U f 0 β Fin.elim0).variation) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let P := packet7C3Parameters w.D
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
    letI : Fact (0 < T) := ⟨hT⟩
    letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
    let V := packet9PilotAmplitudeHistory w g J 0
    let z := zAt w g j
    let z' := zAt w g (j+1)
    let ζ := 1 + z'
    let C := P.shellCovariance c w.L j z
    let X := gmt20NativeShellInput P c w.L z (logNormalized (V j))
    let X' := gmt20NativeShellInput P c w.L z' (logNormalized (V (j+1)))
    let Q := nativeReceivingLowModeProjection c w.L j
    let Q' := nativeReceivingLowModeProjection c w.L (j+1)
    let b := basis (irDim c w.L)
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (k : I) := finiteWindowGroupedCut k.2.1 k.2.2
    let d (k : I) := (K k).directions (fun i => selectedPlaneDirections ∘ (k.2.1 i).2)
    let ν (k : I) := finiteWindowGroupedCutMeasure w g j U
      (Fin.elim0 : Fin 0 → Fin 3) (Fin.elim0 : Fin 0 → Fin (k.1+1)) k.2.1 k.2.2
    let trim (k : I) := nativePositionTrimOfPositiveAtMostTwo (m := 0) (d k)
      (K k).degree_even (K k).degree_pos (Nat.zero_le 2)
    let G := nativePositionTrimGeometryT T R hR
    let A (l : NativePositionLocalLabel 0) := (∑' k, nativePositionContactAmplitude
      (trim k) G (K k).colors ζ (ν k) l) - finiteWindowKineticContacts z' 0 l
    let labels := nativePositionLocalWordLabels
    let B := NativePositionTrimFamilyLabel trim ⊕ NativePositionLocalLabel 0
    let f : B → ℕ := Sum.elim (fun k => (K k.1).degree) (labels.degree 0)
    let colors : ∀ k : B, Fin (f k) → Bool × Bool
      | .inl k => (K k.1).colors
      | .inr l => labels.colors 0 l
    let dirs : ∀ k : B, Fin (f k) → List (Fin 2)
      | .inl k => (trim k.1).directions k.2
      | .inr l => labels.directions 0 l
    let hd (k : B) (l : Fin (f k)) : (dirs k l).length ≤ 2 := by
      rcases k with ⟨k,t⟩ | k
      · exact receiverCap (trim k) (fun l => selectedPlaneDirections_length_le_two
          ((k.2.1 ((K k).pick (.inr (.inr l))).1).2 ((K k).pick (.inr (.inr l))).2)) t l
      · exact nativePositionLocalWordLabels_directions_length_le_two 0 k l
    let word (k : B) : SelectedScalarInputWord :=
      ⟨⟨f k, Sum.rec (fun k => (K k.1).degree_even) (labels.even 0) k,
        Sum.rec (fun k => (K k.1).degree_pos) (labels.positive 0) k⟩,
        fun l => (colors k l, receiverJet (dirs k l) (hd k l))⟩
    let p (k : B) : SectorWord 0 := ⟨(word k).1.val,(word k).2,Fin.elim0⟩
    let row : ∀ k, VM (f k) 0
      | .inl k => nativePositionTrimFamily trim G ζ ν k
      | .inr l => VectorMeasure.dirac 0 (A l)
    scalarPart (V j) ≠ 0 →
    Summable (fun n => ‖scalarPart (stepLogCoefficient C (substitute X) n)‖) →
    (∀ u, HasSum (fun y : SelectedScalarInputWord => b.coord u (Q
      (finiteWindowTransferWord w (Prod.fst ∘ y.2) (selectedPlaneDirections ∘ y.2)
        Fin.elim0 (U y.1.val 0 y.2 Fin.elim0)))) (b.coord u (Q X))) →
    nativeJetFamilyMass (fun k => (K k).degree) T κ ρ R R d ν < ⊤ →
    ∀ e : B → ℝ≥0∞, (∑' k, e k) < ⊤ →
    (∀ k, nativeJetMass T κ ρ (R/2) (R/2) (dirs k) (row k) ≤ e k) →
    ∃ v : ∀ y : SectorWord 0, VM y.1 0,
      (∀ y F, MeasurableSet F → HasSum (fun k : p ⁻¹' {y} =>
        (cast (congrArg (fun q : SectorWord 0 => VM q.1 0)
          (show p k.val = y from k.property)) (row k.val)) F) (v y F)) ∧
      (∀ y, nativeJetMass T κ ρ (R/2) (R/2) (selectedPlaneDirections ∘ y.2.1) (v y) ≤
        ∑' k : p ⁻¹' {y}, e k.val) ∧
      ∀ u, u.Nonempty →
        (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) = 1) →
        (∀ A, b.coord u (Q' A) = b.coord u A) →
        HasSum (fun y : SelectedScalarInputWord => b.coord u (Q'
          (finiteWindowTransferWord w (Prod.fst ∘ y.2) (selectedPlaneDirections ∘ y.2)
            Fin.elim0 (v ⟨y.1.val,y.2,Fin.elim0⟩)))) (b.coord u (Q' X')) := by
  classical
  intro c T P R hR hT V z z' ζ C X X' Q Q' b I K d ν trim G A labels B f colors dirs hd word p row
    hVac hLog hInRead hIn e he hRow
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  have hPerm (k : B) (l : Fin (f k)) :
      (selectedPlaneDirections ((word k).2 l)).Perm (dirs k l) :=
    List.perm_iff_count.mpr (receiverJet_counts _ _ _)
  have hOrder (k : B) :
      ordinaryJetOrder (selectedPlaneDirections ∘ (p k).2.1) = ordinaryJetOrder (dirs k) :=
    Finset.sum_congr rfl fun l _ => (hPerm k l).length_eq
  have hOut (k : B) : nativeJetMass T κ ρ (R/2) (R/2)
      (selectedPlaneDirections ∘ (p k).2.1) (row k) ≤ e k := by
    simp only [nativeJetMass, hOrder]
    exact hRow k
  have hOutMass : nativeJetFamilyMass (fun k => (p k).1) T κ ρ (R/2) (R/2)
      (fun k => selectedPlaneDirections ∘ (p k).2.1) row < ⊤ :=
    (ENNReal.tsum_le_tsum hOut).trans_lt he
  obtain ⟨v,hSigned,hMass⟩ := finiteWindowPreparedFibreMass_of_gradedRows T κ ρ (R/2) (R/2)
    hκ.le hρ (half_pos hR) p (fun k => (word k).1.property.2)
    (fun k => selectedPlaneDirections ∘ (p k).2.1) row (fun _ => rfl) hOutMass
  refine ⟨v,hSigned,?_,?_⟩
  · intro y
    by_cases hy : 0 < y.1
    · exact finiteWindowPreparedFibre_mass_le_of_rowEnvelope T κ ρ (R/2) (R/2)
        hκ.le hρ (half_pos hR) p (fun k => selectedPlaneDirections ∘ (p k).2.1)
        row (fun _ => rfl) v e he hOut hSigned y hy
    · haveI : IsEmpty (p ⁻¹' ({y} : Set (SectorWord 0))) :=
        ⟨fun k => hy ((show p k.val = y from k.property) ▸ (word k.val).1.property.2)⟩
      have hZero : v y = 0 := by
        ext F hF
        rw [← (hSigned y F hF).tsum_eq, tsum_empty, VectorMeasure.zero_apply]
      simp [hZero, nativeJetMass]
  · intro u hu hNeutral hMask
    let test (y : SectorWord 0) (H : VM y.1 0) :=
      b.coord u (Q' (finiteWindowTransferWord w (Prod.fst ∘ y.2.1)
        (selectedPlaneDirections ∘ y.2.1) Fin.elim0 H))
    have hTests (k : B) : test (p k) (row k) =
        b.coord u (finiteWindowTransferWord w (colors k) (dirs k) Fin.elim0 (row k)) := by
      unfold test
      rw [hMask]
      exact congrArg (b.coord u)
        (finiteWindowTransferWord_eq_of_directionPerm w (colors k) _ _ (hPerm k) Fin.elim0 (row k))
    obtain ⟨hGroup,hAbs⟩ := finiteWindowGroupedTransfer_hasSum_of_mass w (j+1) κ ρ (R/2) (R/2)
      hκ.le hρ (half_pos hR) p (fun k => (word k).1.property.2)
      row v Fin.elim0 u hOutMass hMass hSigned
    obtain ⟨_,hActual⟩ := finiteWindowGroupedOrdinaryTrim_coord_eq_of_incoming w g j κ ρ hκ hρ
      U J u hu hNeutral hMask hVac hLog hV hInRead hIn
    have hc : 0 < c := by
      have hh := packet7InitialRadius_half_pos w.D
      change 0 < c/2 at hh
      linarith
    have hMask₀ (H : Alg (irDim c w.L)) : b.coord u (Q H) = b.coord u H := by
      rw [← hMask (Q H)]
      change b.coord u (nativeReceivingLowModeProjection c w.L (j+1)
        (nativeReceivingLowModeProjection c w.L j H)) = _
      rw [nativeReceivingLowModeProjection_succ_apply c w.L hc j, hMask]
    let a : ℂ := (Real.sqrt ((c/2)^3 * P.sqrtDisc) : ℂ)⁻¹
    let G' (k : I) (t : (trim k).Branch) := b.coord u
      (Q (finiteWindowTransferWord w (K k).colors ((trim k).directions t) Fin.elim0
        (row (.inl ⟨k,t⟩))))
    let H (l : NativePositionLocalLabel 0) :=
      (T : ℂ)^2 * nativeOrdinaryLabelledRetainedRead c w.L T a (b.coord u)
        (labels.colors 0 l) (fun k => (labels.directions 0 l k).map ![(1,0),(0,1)]) 0 * A l
    have hBranch (k : I) (t : (trim k).Branch) :
        test (p (.inl ⟨k,t⟩)) (row (.inl ⟨k,t⟩)) = G' k t := by
      exact (hTests (.inl ⟨k,t⟩)).trans (hMask₀ _).symm
    have hLocal (l : NativePositionLocalLabel 0) :
        test (p (.inr l)) (row (.inr l)) = H l := by
      have hN : ∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) =
          ∏ a : Fin 0, finiteWindowTransferCharacter T x (Fin.elim0 a) := by
        simpa using hNeutral
      refine (hTests (.inr l)).trans (Eq.trans
        (finiteWindowTransferWord_coord_dirac_zero w
          (labels.colors 0 l) (labels.directions 0 l) Fin.elim0 (A l) u hN) ?_)
      exact (mul_assoc _ _ _).symm
    have hValue : (∑' k : B, test (p k) (row k)) = b.coord u (Q' X') :=
      (ordinarySuccessor_rows_tsum _ hAbs.of_norm G' H hBranch hLocal).trans hActual
    have hGroup' := hValue ▸ hGroup
    exact groupedReceiving_hasSum_on_vertexIndex Fin.elim0 word row v hSigned test
      (fun y => by unfold test; rw [finiteWindowTransferWord_zero]; simp) _ hGroup'

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
