-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedEmptyCoordinate
public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferWordConservation
import all TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedEmptyCoordinate
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMassRead
import all TiltedIsing.Impl.Reference.PlaneRowCoordinates
import all TiltedIsing.Impl.Reference.PositionMaskedReads

/-! # Reduction of prepared transfer sums to conserving coordinates -/

public section

open MeasureTheory
open scoped BigOperators SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- A source transfer multiplies the test by a scalar phase. Its field
coordinates retain the support of the original position probes. -/
theorem finiteWindowTransferWord_coord_eq_zero_of_not_all_phi
    (w : Window) {f m : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (q : Fin m → ℤ × ℤ) (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L)))
    (hu : ¬ ∀ l ∈ u, InPhiBlock l) :
    (basis _).coord u (finiteWindowTransferWord w β dirs q U) = 0 := by
  classical
  by_cases hf : u.card = f
  · subst f
    obtain ⟨s, hs⟩ := not_forall.mp hu
    obtain ⟨hsu, hs⟩ := not_imp.mp hs
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
    let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let G (x : (Fin u.card ⊕ Fin m) → ℝ × ℝ) (i : Fin u.card) :=
      nativeOrdinaryOccurrenceJet c w.L T a (β i) ((dirs i).map ![(1,0),(0,1)]) (x (.inl i))
    have hProbe (x : (Fin u.card ⊕ Fin m) → ℝ × ℝ) :
        (basis (irDim c w.L)).coord u (ExteriorAlgebra.ιMulti ℂ u.card (G x)) = 0 := by
      rw [show basis (irDim c w.L) =
        Module.Basis.ExteriorAlgebra (Pi.basisFun ℂ (Fin (4*irDim c w.L))) from rfl,
        retainedCoordinate_eq_det (show 2 * (2 * irDim c w.L) = 4 * irDim c w.L by omega)]
      obtain ⟨j, hj⟩ : ∃ j, u.orderEmbOfFin rfl j = s := by
        have : s ∈ Set.range (u.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]
          exact hsu
        exact this
      exact Matrix.det_eq_zero_of_column_eq_zero j fun l => by
        simp only [Matrix.of_apply, hj]
        apply nativeOrdinaryOccurrenceJet_apply_of_not_phi c w.L T a _ _ _ s
        intro i p h
        have hPhi : InPhiBlock (phiIdx i p) := by
          have hi := i.isLt
          cases p <;>
            simp only [InPhiBlock, phiIdx, Fin.val_mk, Bool.false_eq_true, ite_false, ite_true] <;> omega
        exact hs (h ▸ hPhi)
    rw [finiteWindowTransferWord_coord]
    change (∫ᵛ y, (basis _).coord u (ExteriorAlgebra.ιMulti ℂ u.card (G y)) *
      (∏ l, (finiteWindowTransferCharacter T (y (.inr l)) (q l))⁻¹)
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T U]) = 0
    have hZero : (fun y => (basis (irDim c w.L)).coord u
        (ExteriorAlgebra.ιMulti ℂ u.card (G y)) *
          (∏ l, (finiteWindowTransferCharacter T (y (.inr l)) (q l))⁻¹)) = (fun _ => 0) :=
      funext fun y => by rw [hProbe y, zero_mul]
    rw [hZero, VectorMeasure.integral_zero]
  · exact finiteWindowTransferWord_coord_eq_zero_of_card_ne w β dirs q U u hf

/-- On the actual prepared history the signed word sums need only be
constructed on positive even conserving coordinates fixed by the mask. -/
theorem finiteWindow_preparedTransferWord_hasSum_of_conserving
    (w : Window) (g : ℝ) {m n : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (A : Fin m → PilotEntry w → ℂ) (q : Fin m → ℤ × ℤ) (σ : Fin n → Fin m)
    (j : ℕ) (hj : j ≤ jointStop w)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L)
    {I : Type*} (f : I → ℕ) (hf : ∀ i, Even (f i)) (hp : ∀ i, 0 < f i)
    (β : ∀ i, Fin (f i) → Bool × Bool) (d : ∀ i, Fin (f i) → List (Fin 2))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin n) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let Q := nativeReceivingLowModeProjection c w.L j
    let X (t : Fin m → ℂ) := gmt20NativeShellInput (packet7C3Parameters w.D) c w.L (zAt w g j)
      (logNormalized (packet9PilotAmplitudeHistory w g J (fun i e =>
        t i * if e.2.1.val - e.1.val = q i then A i e else 0) j))
    let word (i : I) := finiteWindowTransferWord w (β i) (d i) (q ∘ σ) (U i)
    let target (u : Finset (Fin (4*irDim c w.L))) := iteratedFDeriv ℂ n
      (fun t => (basis _).coord u (Q (X t))) 0 (fun l => Pi.single (σ l) 1)
    (∀ u, u.Nonempty → Even u.card → (∀ l ∈ u, InPhiBlock l) →
      (∀ Z, (basis _).coord u (Q Z) = (basis _).coord u Z) →
      (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) =
        ∏ l, finiteWindowTransferCharacter T x (q (σ l))) →
      HasSum (fun i => (basis _).coord u (word i)) (target u)) →
    ∀ u, HasSum (fun i => (basis _).coord u (Q (word i))) (target u) := by
  classical
  intro c T Q X word target hRead u
  let read := (basis (irDim c w.L)).coord u
  obtain ⟨a, ha, hMask⟩ := coord_receivingProjection c w.L j u
  have hQ (Z : Alg (irDim c w.L)) : read (Q Z) = a * read Z := hMask Z
  rcases ha with h0 | h1
  · have hz (Z : Alg (irDim c w.L)) : read (Q Z) = 0 := by rw [hQ, h0, zero_mul]
    change HasSum (fun i => read (Q (word i))) (iteratedFDeriv ℂ n
      (fun t => read (Q (X t))) 0 (fun l => Pi.single (σ l) 1))
    simp only [hz]
    rw [FiniteWindow.iteratedFDeriv_zeroCoordinate]
    exact hasSum_zero
  · have hKeep (Z : Alg (irDim c w.L)) : read (Q Z) = read Z := by rw [hQ, h1, one_mul]
    let A' (s : Fin m) (e : PilotEntry w) := if e.2.1.val - e.1.val = q s then A s e else 0
    have hZero (hv : target u = 0) (hw : ∀ i, read (word i) = 0) :
        HasSum (fun i => read (Q (word i))) (target u) :=
      hv.symm ▸ hasSum_zero.congr_fun (fun i => (hKeep _).trans (hw i))
    by_cases hu : u.Nonempty
    · by_cases he : Even u.card
      · by_cases hphi : ∀ l ∈ u, InPhiBlock l
        · by_cases hc : ∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) =
              ∏ l, finiteWindowTransferCharacter T x (q (σ l))
          · exact (hRead u hu he hphi hKeep hc).congr_fun (fun i => hKeep _)
          · exact finiteWindow_preparedTransferWord_hasSum_of_nonconserving
              w g J A q σ j hModes u hphi f hf β d U (not_forall.mp hc)
        · exact hZero (finiteWindow_preparedCoordinateJet_eq_zero_of_not_all_phi w g J A' σ j u hphi)
            (fun i => finiteWindowTransferWord_coord_eq_zero_of_not_all_phi w (β i) (d i)
              (q ∘ σ) (U i) u hphi)
      · have ho : Odd u.card := Nat.not_even_iff_odd.mp he
        exact hZero (finiteWindow_preparedCoordinateJet_odd w g J A' σ j u ho)
          (fun i => finiteWindowTransferWord_coord_eq_zero_of_card_ne w (β i) (d i) (q ∘ σ) (U i)
            u (fun h => he (h ▸ hf i)))
    · have he : u = ∅ := Finset.not_nonempty_iff_eq_empty.mp hu
      subst u
      exact hZero (finiteWindow_preparedCoordinateJet_empty w g J A' σ j hj hreg)
        (fun i => finiteWindowTransferWord_coord_eq_zero_of_card_ne w (β i) (d i) (q ∘ σ) (U i)
          ∅ (by simpa using (hp i).ne))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
