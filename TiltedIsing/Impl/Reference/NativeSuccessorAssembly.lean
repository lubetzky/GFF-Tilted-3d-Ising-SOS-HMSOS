-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeSuccessorOrders
public import TiltedIsing.Impl.Reference.NativeSuccessorMassReadout
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.ReceivingContractions
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import TiltedIsing.Impl.Reference.GMT17PureLocalFirstReadout
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Tactic

/-! # Trimmed order sums on the outgoing receiving mask -/

public section

open Filter MeasureTheory PowerSeries
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- Flatten the Taylor remainder rows and the outgoing contact rows on a
single set of labels. The contact created at each order is subtracted before
summing the remainder. The separate contact rows restore the summed finite
contact, in particular when written as a limiting contact plus its defect. -/
theorem hasSum_nativeSuccessorTrimRows_of_orders
    {J : Type*} {I : ℕ → Type*}
    (row : J ⊕ (Σ n, I n) → ℂ) (raw contact : ℕ → ℂ)
    {value localValue : ℂ}
    (hRaw : HasSum raw value)
    (hContact : HasSum contact localValue)
    (hLocal : HasSum (fun a => row (.inl a)) localValue)
    (hOrder : ∀ n, HasSum (fun a => row (.inr ⟨n, a⟩)) (raw n - contact n))
    (hAbs : Summable (fun a : Σ n, I n => ‖row (.inr a)‖)) :
    HasSum row value := by
  have hTail := (hRaw.sub hContact).sigma_of_hasSum hOrder hAbs.of_norm
  simpa only [sub_add_cancel, add_comm localValue] using hLocal.sum hTail

private theorem nativeReceiving_coord_projected
    (c L : ℝ) (j : ℕ) (u : Finset (Fin (4 * irDim c L))) (Y : Alg (irDim c L)) :
    (basis _).coord u (nativeReceivingLowModeProjection c L j Y) =
      (∏ i ∈ u, if blockMode i ∈ lowShellModes c L j then (1 : ℂ) else 0) *
        (basis _).coord u Y := by
  rw [nativeReceivingLowModeProjection_eq]
  exact repr_torus _ Y u

/-- Positive-degree rows on the receiving mask determine every invariant
linear readout of a scalar-free target. A rowwise masked identity can
transport the result to another coefficient representation. -/
theorem nativeSuccessorReadout_of_positiveCoordinates
    {I : Type*} (c L T : ℝ) [Fact (0 < T)] (j m : ℕ) (a : ℂ)
    (f : I → ℕ) (β : ∀ l, Fin (f l) → Bool × Bool)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin m) → ℝ × ℝ) ℂ)
    (hDegree : ∀ l, 0 < f l) (target : Alg (irDim c L))
    (hTarget : scalarPart target = 0) (after : I → Alg (irDim c L)) :
    let mask := nativeReceivingLowModeProjection c L j
    let row l := nativeSuccessorPairedJetWord c L T a (β l) (dirs l) (U l)
    (∀ l, mask (after l) = mask (row l)) →
    (∀ u, u.Nonempty → HasSum (fun l => (basis _).coord u (mask (row l)))
      ((basis _).coord u (mask target))) →
    ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ Y, read (mask Y) = read Y) →
      HasSum (fun l => read (after l)) (read (mask target)) := by
  classical
  intro mask row hAfter hCoords read hRead
  have hScalar (l : I) : scalarPart (row l) = 0 := by
    change (basis _).coord ∅ (row l) = 0
    rw [coord_nativeSuccessorPairedJetWord]
    unfold nativeSuccessorPairedJetCoord
    have hZero (x : (Fin (f l) ⊕ Fin m) → ℝ × ℝ) :
        (basis (irDim c L)).coord ∅ (ExteriorAlgebra.ιMulti ℂ (f l)
          (fun i => nativeOrdinaryOccurrenceJet c L T a (β l i)
            ((dirs l i).map (![(1,0), (0,1)] : Fin 2 → ℝ × ℝ)) (x (.inl i)))) = 0 := by
      exact coord_wedge_eq_zero_of_card_ne _ ∅ (2 * irDim c L) (by omega)
        (Nat.ne_of_lt (hDegree l))
    simp only [hZero, VectorMeasure.integral_zero]
  have hAll (u : Finset (Fin (4 * irDim c L))) :
      HasSum (fun l => (basis _).coord u (mask (row l))) ((basis _).coord u (mask target)) := by
    by_cases hu : u.Nonempty
    · exact hCoords u hu
    · rw [Finset.not_nonempty_iff_eq_empty.mp hu]
      simp only [mask, nativeReceiving_coord_projected, Finset.prod_empty, one_mul]
      change HasSum (fun l => scalarPart (row l)) (scalarPart target)
      simp only [hScalar, hTarget, hasSum_zero]
  have hLinear (Y : Alg (irDim c L)) :
      read Y = ∑ u, (basis _).coord u Y * read (basis _ u) := by
    conv_lhs => rw [← (basis (irDim c L)).sum_repr Y]
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
  have hSum := hasSum_sum (s := (Finset.univ : Finset (Finset (Fin (4 * irDim c L)))))
    (fun u _ => (hAll u).mul_right (read (basis _ u)))
  simp_rw [← hLinear] at hSum
  refine hSum.congr_fun fun l => ?_
  rw [← hRead (after l), hAfter]

/-- Assemble the positive-field readouts of both actual successors at depth
`j+1` from the order-wise signed trim. In sector zero, order zero includes
the next kinetic subtraction and every order has the next field division.
In sector one, order zero comes from the marked weight and the incoming
field division is already in its marked series. Each sector uses its own
comparison labels, with the same labels available for a sampled family. -/
theorem nativeSuccessorTrimmedCoordinates_of_orderRows
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ)
    (hUV : ∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
      packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian g L N) ≠ 0)
    (hIR : ∀ k < j, nativeReceivingVacuum D g L k ≠ 0)
    {J : Fin 2 → Type*} {I : Fin 2 → ℕ → Type*}
    (κ ρ s r : ℝ) [Fact (0 < packet7InitialRadius D / 2 * L)]
    [Fact (0 < r * (packet7InitialRadius D / 2 * L))]
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) :
    let c := packet7InitialRadius D
    let T := c / 2 * L
    let P := packet7C3Parameters D
    let a : ℂ := (Real.sqrt ((c/2)^3 * P.sqrtDisc) : ℂ)⁻¹
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let X := substitute (gmt20NativeShellInput P c L (nativeStepRatio D g j) (V j L))
    let C := nativeReceivingCovariance D g L j
    let A := stepLogCoefficient C X
    let z := nativeStepRatio D g (j+1)
    let K := localQuadratic c L (fun _ => 0) (fun w =>
      (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc))
    let S := gmt20NativeSourcePotential P packet7C3UVProfile c packet7Gaussian g w w
    let B := markedStepLogSeries (partialWick C) X
      (substitute (rescaleEven (nativeDivisor D g j)⁻¹ (S j L)))
    let mask := nativeReceivingLowModeProjection c L (j+1)
    let Coord := Finset (Fin (4 * irDim c L))
    let raw (m : Fin 2) (n : ℕ) : Alg (irDim c L) :=
      Fin.cases (rescaleEven (1+z)⁻¹ (A (n+1) - if n = 0 then K else 0))
        (fun _ => coeff n B) m
    let Label (m : Fin 2) := J m ⊕ (Σ n, I m n)
    let target (m : Fin 2) : Alg (irDim c L) :=
      Fin.cases (gmt20NativeShellInput P c L z (V (j+1) L)) (fun _ => S (j+1) L) m
    Summable (fun n => ‖scalarPart (A n)‖) →
    ∀ (f : ∀ m, Label m → ℕ)
      (β : ∀ m l, Fin (f m l) → Bool × Bool)
      (dirs : ∀ m l, Fin (f m l) → List (Fin 2)),
      (∀ m l i, (dirs m l i).length ≤ 2) →
      ∀ (U : ∀ m l, VectorMeasure ((Fin (f m l) ⊕ Fin m.val) → ℝ × ℝ) ℂ)
        [∀ m l, IsFiniteMeasure (U m l).variation],
      (∀ m, nativeJetFamilyMass (f m) T κ ρ s r (dirs m) (U m) < ⊤) →
      let row m l := nativeSuccessorPairedJetWord c L T a (β m l) (dirs m l) (U m l)
      let read (u : Coord) := fun Y => (basis _).coord u (mask Y)
      ∀ (contact : Fin 2 → Coord → ℕ → ℂ) (localValue : Fin 2 → Coord → ℂ),
      (∀ m u, u.Nonempty → HasSum (contact m u) (localValue m u)) →
      (∀ m u, u.Nonempty → HasSum (fun l => read u (row m (.inl l))) (localValue m u)) →
      (∀ m u, u.Nonempty → ∀ n,
        HasSum (fun l => read u (row m (.inr ⟨n, l⟩))) (read u (raw m n) - contact m u n)) →
      nativeReceivingVacuum D g L j ≠ 0 ∧
        (∀ m u, u.Nonempty → HasSum (fun l => read u (row m l)) (read u (target m))) ∧
        ∀ m, (∀ l, 0 < f m l) →
          ∀ test : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ Y, test (mask Y) = test Y) →
            HasSum (fun l => test (row m l)) (test (mask (target m))) := by
  intro c T P a V X C A z K S B mask Coord raw Label target hVac f β dirs hdirs U _ hMass
    row read contact localValue hContact hLocal hOrder
  obtain ⟨hW, hOrdinary⟩ := nativeOrdinarySuccessor_coord_hasSum_of_vacuumLog D g L j hUV hIR hVac
  have hSource := nativeSourceSuccessor_coord_hasSum_of_vacuumLog D g w L j hUV hIR hVac
  have hCoords : ∀ m u, u.Nonempty →
      HasSum (fun l => read u (row m l)) (read u (target m)) := by
    intro m u hu
    have hRaw₀ : HasSum (fun n => (basis _).coord u (raw m n)) ((basis _).coord u (target m)) := by
      refine Fin.cases (motive := fun m => HasSum (fun n => (basis _).coord u (raw m n))
        ((basis _).coord u (target m))) ?_ (fun _ => ?_) m
      · refine ((hOrdinary u hu).2).congr_fun fun n => ?_
        change (basis _).coord u (rescaleEven (1+z)⁻¹ (A (n+1) - if n = 0 then K else 0)) = _
        rw [coord_rescaleEven, map_sub]
        by_cases hn : n = 0 <;> simp only [hn, ite_true, ite_false, map_zero] <;> rfl
      · exact hSource u hu
    let W : ℂ := ∏ i ∈ u, if blockMode i ∈ lowShellModes c L (j+1) then 1 else 0
    have hRead (Y : Alg (irDim c L)) : read u Y = W * (basis _).coord u Y :=
      nativeReceiving_coord_projected c L (j+1) u Y
    have hRaw : HasSum (fun n => read u (raw m n)) (read u (target m)) := by
      simp only [hRead]
      exact hRaw₀.mul_left W
    have hSum := summable_norm_nativeSuccessorPairedJetCoord_of_mass (f m) c L T κ ρ s r
      hκ hρ hs a u hu (β m) (dirs m) (hdirs m) (U m) (hMass m)
    have hAbs : Summable (fun l : Σ n, I m n => ‖read u (row m (.inr l))‖) := by
      have H : Summable (fun l : Label m => ‖read u (row m l)‖) := by
        simpa only [row, hRead, coord_nativeSuccessorPairedJetWord, norm_mul] using hSum.mul_left ‖W‖
      exact H.comp_injective Sum.inr_injective
    exact hasSum_nativeSuccessorTrimRows_of_orders (fun l => read u (row m l))
      (fun n => read u (raw m n)) (contact m u) hRaw (hContact m u hu)
      (hLocal m u hu) (hOrder m u hu) hAbs
  refine ⟨hW, hCoords, ?_⟩
  intro m hDegree test hTest
  have hScalar : scalarPart (target m) = 0 := by
    refine Fin.cases (motive := fun m => scalarPart (target m) = 0) ?_ (fun _ => ?_) m
    · change scalarPart (gmt20NativeShellInput P c L z (V (j+1) L)) = 0
      rw [gmt20NativeShellInput, scalarPart_rescaleEven, map_sub, scalarPart_localQuadratic, sub_zero]
      exact scalarPart_logNormalized hW
    · change scalarPart (gmt20NativeSourcePotential P packet7C3UVProfile c packet7Gaussian
        g w w (j+1) L) = 0
      rw [gmt20NativeSourcePotential]
      unfold gmt20NativeLogInsertion
      rw [map_sub, scalarPart_algebraMap, sub_self]
  exact nativeSuccessorReadout_of_positiveCoordinates c L T (j+1) m.val a
    (f m) (β m) (dirs m) (U m) hDegree (target m) hScalar (row m)
    (fun _ => rfl) (hCoords m) test hTest

end TiltedIsing.Impl.Reference.Packet7R1
