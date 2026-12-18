-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferUVWords
public import TiltedIsing.Impl.RG.SelectedReceivingHistorySeries
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMarkedTrim

/-! # Summing the actual finite UV measures before receiving tests -/

public section

open MeasureTheory Set Metric
open scoped BigOperators ENNReal NNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The marked UV row with the calibrations kept on their own
source slots. The transfer is tested after this row is constructed. -/
@[expose] noncomputable def finiteWindowMarkedUVRow
    (w : Window) (g : ℝ) (top : NativeUVC3TopDilation) (N : ℕ)
    {f m : ℕ} (hf : 0 < f) (B : Fin m → ℤˣ → ℂ)
    (β : Fin f → Bool × Bool) (r : ℕ) (ω : Fin m → ℤˣ) : VM f m :=
  let P := packet7C3Parameters w.D
  let s := packet7InitialRadius w.D / 2
  let T := s*w.L
  let hs := packet7InitialRadius_half_pos w.D
  let hT := mul_pos hs w.pos
  let : Fact (0 < T) := ⟨hT⟩
  let pin : Fin f ⊕ Fin m := .inl ⟨0, hf⟩
  ((1+zAt w g 0)⁻¹ ^ (f/2) * (((g : ℂ) / (P.discriminant : ℂ))^r *
      ∏ i, ((s : ℂ) * P.sqrtDisc * packet9InitialDensity w.D g (ω i))⁻¹) *
      (m.factorial : ℂ) * ∏ i, B i (ω i)) •
    nativeUVC3TopCoefficient T s hT hs top 0 N r (fun i => decide (ω i = 1)) β pin

/-- The signed sum over coupling orders and chirality assignments can
be taken in the pinned UV measures. The grouped seed is independent of
the subsequently tested transfer and exterior coordinate. -/
theorem finiteWindowTransferUV_groupedMarkedWords_of_mass
    (w : Window) (g : ℝ) (top : NativeUVC3TopDilation) (N : ℕ)
    {f m : ℕ} (hf : 0 < f) (B : Fin m → ℤˣ → ℂ) :
    let row (β : Fin f → Bool × Bool) (i : ℕ × (Fin m → ℤˣ)) :=
      finiteWindowMarkedUVRow w g top N hf B β i.1 i.2
    (∀ β, (∑' i, (row β i).variation univ) ≠ ⊤) →
    ∃ V : (Fin f → Bool × Bool) → VM f m,
      (∀ β, (V β).variation ≤ Measure.sum (fun i => (row β i).variation)) ∧
      (∀ β E, MeasurableSet E → HasSum (fun i => row β i E) (V β E)) ∧
      ∀ (q : Fin m → ℤ × ℤ) (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))),
        HasSum (fun r : ℕ => ∑ ω, ∑ β, (basis _).coord u
          (finiteWindowTransferWord w β (fun _ => []) q (row β (r,ω))))
          (∑ β, (basis _).coord u (finiteWindowTransferWord w β (fun _ => []) q (V β))) := by
  classical
  intro row hMass
  choose V hV using fun β => exists_receivingWord_of_historyMass (row β) (hMass β)
  have hVar (β : Fin f → Bool × Bool) :
      (V β).variation ≤ Measure.sum (fun i => (row β i).variation) :=
    receivingWord_variation_le_of_setwise (row β) (V β) (hMass β) (hV β)
  refine ⟨V, hVar, hV, fun q u => ?_⟩
  let read (β : Fin f → Bool × Bool) (U : VM f m) :=
    (basis (irDim (packet7InitialRadius w.D) w.L)).coord u
      (finiteWindowTransferWord w β (fun _ => []) q U)
  have hRows (β : Fin f → Bool × Bool) (i : ℕ × (Fin m → ℤˣ)) :
      IsFiniteMeasure (row β i).variation :=
    ⟨(ENNReal.le_tsum i).trans_lt (lt_top_iff_ne_top.mpr (hMass β))⟩
  have hGrouped (β : Fin f → Bool × Bool) : IsFiniteMeasure (V β).variation := by
    refine ⟨((hVar β) univ).trans_lt ?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    exact lt_top_iff_ne_top.mpr (hMass β)
  have hRead (β : Fin f → Bool × Bool) : HasSum (fun i => read β (row β i)) (read β (V β)) := by
    let : IsFiniteMeasure (V β).variation := hGrouped β
    let : ∀ i, IsFiniteMeasure (row β i).variation := hRows β
    exact finiteWindowTransferWord_coord_hasSum_of_setwise w β (fun _ => []) q
      (row β) (V β) (hMass β) (hV β) u
  have hSum := hasSum_sum (s := Finset.univ) (fun β _ => hRead β)
  exact hSum.prod_fiberwise (fun r => hasSum_fintype _)

/-- On an invariant receiving coordinate, the grouped marked UV
measures have the actual prepared jet. The prescribed profile must
select exactly one transfer per slot, with its given coefficients. -/
theorem finiteWindowTransferUV_groupedMarkedCoord_of_mass
    (w : Window) (g : ℝ) {m : ℕ} (hm : 0 < m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (M : Fin m → ℤˣ → (ℝ × ℝ) → ℂ)
    {R : ℝ≥0} (hR : 0 < R) (hg : ‖(g : ℂ)‖ < R)
    (hN : packet7InitialRadius w.D ≤ gmt20NativeUVRadius w.M)
    (hVac : ∀ u ∈ closedBall (0 : ℂ) R,
      scalarPart (gmt20NativeUVWeight (packet7C3Parameters w.D) packet7C3UVProfile
        (packet7InitialRadius w.D) packet7Gaussian u w.L w.M) ≠ 0)
    (k : ℤ) (hk : (2 : ℝ)^k ≤ packet7InitialRadius w.D / 2)
    (top : NativeUVC3TopDilation) (N : ℕ) (hCut : (w.M : ℤ) = (N : ℤ)+k+1)
    (hTop : ∀ n, (packet7C3Parameters w.D).uvCutoff w.L ((N : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius w.D / 2)*w.L) top N n)
    (hTopN : 1 ≤ N) (hSide : 1 ≤ packet7InitialRadius w.D / 2 * w.L)
    {S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))} (hS : S.Nonempty)
    (hMask : ∀ Y, (basis _).coord S (nativeReceivingLowModeProjection
      (packet7InitialRadius w.D) w.L 0 Y) = (basis _).coord S Y)
    (q : Fin m → ℤ × ℤ) (B : Fin m → ℤˣ → ℂ) :
    let P := packet7C3Parameters w.D
    let c := packet7InitialRadius w.D
    let s := c/2
    let T := s*w.L
    let hs : 0 < s := packet7InitialRadius_half_pos w.D
    let hT : 0 < T := mul_pos hs w.pos
    let : Fact (0 < T) := ⟨hT⟩
    let hf := Finset.card_pos.mpr hS
    let U (β : Fin S.card → Bool × Bool) (r : ℕ) (ω : Fin m → ℤˣ) :=
      nativeUVC3TopCoefficient T s hT hs top 0 N r (fun i => decide (ω i = 1)) β (.inl ⟨0,hf⟩)
    let row (β : Fin S.card → Bool × Bool) (i : ℕ × (Fin m → ℤˣ)) :=
      finiteWindowMarkedUVRow w g top N hf B β i.1 i.2
    let b (i : Fin m) (χ : ℤˣ) :=
      packet7C3WardPeriodizedFourier w.D w.L (fun p =>
        M i χ p * packet9BareProfileFourier J (fun _ => 1) i χ p)
    let V (t : Fin m → ℂ) :=
      packet9PilotAmplitudeHistory w g J (fun i e => t i * M i e.2.2
        (P.modeMomentum w.L e.2.1.val - P.modeMomentum w.L e.1.val)) 0
    let z := zAt w g 0
    (∀ i χ p, b i χ p = if p = q i then B i χ else 0) →
    (∀ β r ω, IsFiniteMeasure (U β r ω).variation) →
    (∀ β, (∑' i, (row β i).variation univ) ≠ ⊤) →
    ∃ A : (Fin S.card → Bool × Bool) → VM S.card m,
      (∀ β, (A β).variation ≤ Measure.sum (fun i => (row β i).variation)) ∧
      (∀ β E, MeasurableSet E → HasSum (fun i => row β i E) (A β E)) ∧
      (∑ β, (basis _).coord S (finiteWindowTransferWord w β (fun _ => []) q (A β))) =
        gmt20MixedDerivative (fun t => (basis _).coord S (nativeReceivingLowModeProjection c w.L 0
          (gmt20NativeShellInput P c w.L z (logNormalized (V t))))) := by
  classical
  intro P c s T hs hT _ hf U row b V z hProfile hFin hMass
  let read (β : Fin S.card → Bool × Bool) (μ : VM S.card m) :=
    (basis (irDim c w.L)).coord S (finiteWindowTransferWord w β (fun _ => []) q μ)
  obtain ⟨A, hVar, hSetwise, hGroup⟩ :=
    finiteWindowTransferUV_groupedMarkedWords_of_mass w g top N hf B hMass
  refine ⟨A, hVar, hSetwise, ?_⟩
  have hOrder := finiteWindowTransferUV_preparedMarkedCoord_hasSum_words
    w g hm J M hR hg hN hVac k hk top N hCut hTop hTopN hSide hS hMask q
    (fun i χ p hp => by
      change b i χ p = 0
      rw [hProfile, ite_eq_right hp])
  have hAt (i : Fin m) (χ : ℤˣ) : b i χ (q i) = B i χ := by
    rw [hProfile, if_pos rfl]
  have hTerm (r : ℕ) :
      (∑ ω, ∑ β, read β (row β (r,ω))) =
      (1+z)⁻¹ ^ (S.card/2) * ∑ ω : Fin m → ℤˣ,
        (((g : ℂ) / (P.discriminant : ℂ))^r *
          ∏ i, ((s : ℂ) * P.sqrtDisc * packet9InitialDensity w.D g (ω i))⁻¹) *
          (m.factorial : ℂ) * ∑ β, (∏ i, b i (ω i) (q i)) * read β (U β r ω) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    let : IsFiniteMeasure (U β r ω).variation := hFin β r ω
    unfold row finiteWindowMarkedUVRow
    dsimp only
    change read β (_ • U β r ω) = _
    rw [show ∀ η : ℂ, read β (η • U β r ω) = η * read β (U β r ω) from fun _ =>
      finiteWindowTransferWord_coord_smul w β (fun _ => []) q (U β r ω) _ S]
    simp only [hAt]
    ring
  exact (hGroup q S).unique (hOrder.congr_fun hTerm)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
