-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferSupportAssembly
import all TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedEmptyCoordinate
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMassRead
import all TiltedIsing.Impl.Reference.PositionMaskedReads

/-! # Conserving signed sums with a prescribed empty-coordinate guard -/

public section

open MeasureTheory
open scoped BigOperators SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- A signed reconstruction on conserving positive coordinates extends
to the whole receiving mask when the empty coordinate vanishes. -/
theorem finiteWindow_preparedTransferWord_hasSum_of_conserving_and_empty
    (w : Window) (g : ℝ) {m n : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (A : Fin m → PilotEntry w → ℂ) (q : Fin m → ℤ × ℤ) (σ : Fin n → Fin m)
    (j : ℕ)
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
    target ∅ = 0 →
    (∀ u, u.Nonempty → Even u.card → (∀ l ∈ u, InPhiBlock l) →
      (∀ Z, (basis _).coord u (Q Z) = (basis _).coord u Z) →
      (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) =
        ∏ l, finiteWindowTransferCharacter T x (q (σ l))) →
      HasSum (fun i => (basis _).coord u (word i)) (target u)) →
    ∀ u, HasSum (fun i => (basis _).coord u (Q (word i))) (target u) := by
  classical
  intro c T Q X word target hEmpty hRead u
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
      exact hZero hEmpty
        (fun i => finiteWindowTransferWord_coord_eq_zero_of_card_ne w (β i) (d i) (q ∘ σ) (U i)
          ∅ (by simpa using (hp i).ne))

/-- For the ordinary prepared input the actual vacuum alone supplies the
empty coordinate of the signed reconstruction. -/
theorem finiteWindowOrdinaryPrepared_hasSum_of_conserving_and_vacuum
    (w : Window) (g : ℝ) (j : ℕ)
    (J : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L)
    {I : Type*} (f : I → ℕ) (he : ∀ i, Even (f i)) (hf : ∀ i, 0 < f i)
    (β : ∀ i, Fin (f i) → Bool × Bool) (d : ∀ i, Fin (f i) → List (Fin 2))
    (row : ∀ i, VM (f i) 0) [∀ i, IsFiniteMeasure (row i).variation] :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let Q := nativeReceivingLowModeProjection c w.L j
    let X := gmt20NativeShellInput (packet7C3Parameters w.D) c w.L (zAt w g j)
      (logNormalized (packet9PilotAmplitudeHistory w g J 0 j))
    let word (i : I) := finiteWindowTransferWord w (β i) (d i) Fin.elim0 (row i)
    let read (u : Finset (Fin (4*irDim c w.L))) := (basis (irDim c w.L)).coord u
    scalarPart (packet9PilotAmplitudeHistory w g J 0 j) ≠ 0 →
    (∀ u, u.Nonempty → (∀ Y, read u (Q Y) = read u Y) →
      (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) = 1) →
      HasSum (fun i => read u (word i)) (read u (Q X))) →
    ∀ u, HasSum (fun i => read u (Q (word i))) (read u (Q X)) := by
  intro c T Q X word read hVac hRead
  have h := finiteWindow_preparedTransferWord_hasSum_of_conserving_and_empty (m := 0) (n := 0)
    w g J 0 Fin.elim0 Fin.elim0 j hModes f he hf β d row
  have hEmpty (t : Fin 0 → ℂ) : (fun (i : Fin 0) (e : PilotEntry w) =>
    t i * if e.2.1.val - e.1.val = (Fin.elim0 : Fin 0 → ℤ × ℤ) i then 0 else 0) =
      (0 : Fin 0 → PilotEntry w → ℂ) := Subsingleton.elim _ _
  have hq : ((Fin.elim0 : Fin 0 → ℤ × ℤ) ∘ (Fin.elim0 : Fin 0 → Fin 0)) = Fin.elim0 :=
    Subsingleton.elim _ _
  simp only [iteratedFDeriv_zero_apply, Pi.zero_apply, Fin.prod_univ_zero, hq, hEmpty] at h
  have hEmpty : read ∅ (Q X) = 0 := by
    change scalarPart (Q X) = 0
    rw [nativeReceivingLowModeProjection_scalarPart]
    exact gmt20NativeShellInput_scalarPart_eq_zero_of_scalarPart_eq_zero _ _ _ _
      _ (scalarPart_logNormalized hVac)
  exact h hEmpty (fun u hu _ _ hMask hNeutral => hRead u hu hMask hNeutral)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
