-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinStepRead
public import TiltedIsing.Impl.Reference.NativeTransferRepresentation
import all TiltedIsing.Impl.Reference.ReceivingContractions
import all TiltedIsing.Impl.Reference.PositionMaskedReads
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedSeries

public section

open Filter MeasureTheory PowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- Both ordered source slots of a transfer order belong to the root. -/
@[expose] def twoSourceTransferRootSlots (r : ℕ) :
    Fin 2 ≃ Σ k : Fin (r+1), Fin (Fin.cases 2 (fun _ => 0) k) where
  toFun l := ⟨0, l⟩
  invFun p := (Fin.cases (motive := fun k => Fin (Fin.cases 2 (fun _ => 0) k) → Fin 2)
    id (fun _ => Fin.elim0) p.1) p.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨k, l⟩
    revert l
    refine Fin.cases ?_ (fun k l => Fin.elim0 l) k
    intro l
    rfl

/-- At a conserving coordinate, the rooted transfer order sums the
retained-subset reads on the very measures used for the two-source step mass.
Order zero uses the same root, with the ordinary tuple empty. -/
theorem selectedNativeTwoSourceTransferOrder_hasSum_retainedSubsets
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights × DressedSourceParameter s.val b)
    (g : ℂ) (j r : ℕ) (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L) {I H : Type} {f : I → ℕ} {m : H → ℕ}
    (hf : ∀ a, Even (f a)) (hm : ∀ a, Even (m a))
    (β : ∀ a, Fin (f a) → Bool × Bool) (γ : ∀ a, Fin (m a) → Bool × Bool)
    (dirs : ∀ a, Fin (f a) → List (Fin 2)) (marks : ∀ a, Fin (m a) → List (Fin 2))
    (hDirs : ∀ a l, (dirs a l).length ≤ 2) (hMarks : ∀ a l, (marks a l).length ≤ 2)
    (U : ∀ a, VM (f a) 0) (Z : ∀ a, VM (m a) 2)
    [∀ a, IsFiniteMeasure (U a).variation] [∀ a, IsFiniteMeasure (Z a).variation]
    (q : Fin 2 → ℤ × ℤ) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
    letI : Fact (0 < ((2 : ℝ)^j)⁻¹ * T) := ⟨mul_pos (by positivity) Fact.out⟩
    let w : Window := ⟨D, L, hL, 0⟩
    let C := nativeReceivingCovariance D g L j
    let Q := nativeReceivingLowModeProjection c L j
    let B := basis (irDim c L)
    let V := gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g
    let A := gmt20NativeShellInput (packet7C3Parameters D) c L (nativeStepRatio D g j) (V j L)
    (∀ v, HasSum (fun a => B.coord v (Q (finiteWindowTransferWord w (β a) (dirs a) Fin.elim0 (U a))))
      (B.coord v (Q A))) →
    ∀ (x : Alg (irDim c L)), parityMap _ x = x →
    (∀ v, HasSum (fun a => B.coord v (Q (finiteWindowTransferWord w (γ a) (marks a) q (Z a))))
      (B.coord v (Q x))) →
    ∀ u, u.Nonempty → (∀ X, B.coord u (Q X) = B.coord u X) →
    (∀ y, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T y l) =
      ∏ l, finiteWindowTransferCharacter T y (q l)) →
    HasSum (fun p : H × (Fin r → I) =>
        let d : Fin (r+1) → ℕ := Fin.cases (m p.1) (fun k => f (p.2 k))
        let col : ∀ k, Fin (d k) → Bool × Bool :=
          Fin.cases (motive := fun k => Fin (d k) → _)
            (by simpa only [d, Fin.cases_zero] using γ p.1)
            (fun k => by simpa only [d, Fin.cases_succ] using β (p.2 k))
        let dir : ∀ k, Fin (d k) → List (Fin 2) :=
          Fin.cases (motive := fun k => Fin (d k) → _)
            (by simpa only [d, Fin.cases_zero] using marks p.1)
            (fun k => by simpa only [d, Fin.cases_succ] using dirs (p.2 k))
        let src : Fin (r+1) → ℕ := Fin.cases 2 (fun _ => 0)
        let μ : ∀ k, VM (d k) (src k) :=
          Fin.cases (motive := fun k => VM (d k) (src k))
            (by simpa only [d, src, Fin.cases_zero] using Z p.1)
            (fun k => by simpa only [d, src, Fin.cases_succ] using U (p.2 k))
        let ν (k : Fin (r+1)) := (if k = 0 then (nativeDivisor D g j)⁻¹ else 1)^(d k/2) • μ k
        ∑ K : NativePositionRetainedSubset d col, B.coord u
          (finiteWindowTransferWord w K.colors (K.directions dir) q
            (K.coefficient (nativePositionShellGeometryT D g j L) 0 dir
              (twoSourceTransferRootSlots r) ν (fun _ => 1) 1)))
      (B.coord u (coeff r (markedStepLogSeries (partialWick C) (substitute A)
        (substitute (rescaleEven (nativeDivisor D g j)⁻¹ x))))) := by
  intro D c T w C Q B V A hOrd x hx hJoint u hu hMask hCharge
  let Y a := finiteWindowTransferWord w (β a) (dirs a) Fin.elim0 (U a)
  let J a := finiteWindowTransferWord w (γ a) (marks a) q (Z a)
  have h := nativeMarkedOrder_hasSum_of_maskedRows_of_even D g L j r x hx Y J
    (fun v => (hOrd v).summable.norm) hOrd (fun v => (hJoint v).summable.norm) hJoint (B.coord u) hMask
  refine h.congr_fun fun p => ?_
  let d : Fin (r+1) → ℕ := Fin.cases (m p.1) (fun k => f (p.2 k))
  let col : ∀ k, Fin (d k) → Bool × Bool :=
    Fin.cases (motive := fun k => Fin (d k) → _)
      (by simpa only [d, Fin.cases_zero] using γ p.1)
      (fun k => by simpa only [d, Fin.cases_succ] using β (p.2 k))
  let dir : ∀ k, Fin (d k) → List (Fin 2) :=
    Fin.cases (motive := fun k => Fin (d k) → _)
      (by simpa only [d, Fin.cases_zero] using marks p.1)
      (fun k => by simpa only [d, Fin.cases_succ] using dirs (p.2 k))
  let src : Fin (r+1) → ℕ := Fin.cases 2 (fun _ => 0)
  let μ : ∀ k, VM (d k) (src k) :=
    Fin.cases (motive := fun k => VM (d k) (src k))
      (by simpa only [d, src, Fin.cases_zero] using Z p.1)
      (fun k => by simpa only [d, src, Fin.cases_succ] using U (p.2 k))
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  letI : Fact (0 < ((2 : ℝ)^j)⁻¹ * T) := ⟨mul_pos (by positivity) Fact.out⟩
  letI (k : Fin (r+1)) : IsFiniteMeasure (μ k).variation :=
    Fin.cases (motive := fun k => IsFiniteMeasure (μ k).variation)
      (by simpa only [μ, Fin.cases_zero] using inferInstanceAs (IsFiniteMeasure (Z p.1).variation))
      (fun k => by simpa only [μ, Fin.cases_succ] using inferInstanceAs
        (IsFiniteMeasure (U (p.2 k)).variation)) k
  have hEven (k : Fin (r+1)) : Even (d k) :=
    Fin.cases (motive := fun k => Even (d k)) (hm _) (fun _ => hf _) k
  have hDir (k : Fin (r+1)) : ∀ l, (dir k l).length ≤ 2 :=
    Fin.cases (motive := fun k => ∀ l, (dir k l).length ≤ 2) (hMarks _) (fun _ => hDirs _) k
  have hTuple := selectedNativeTwoSourceTransferTuple_coord_eq_cumulant P i g j hz hL hEven
    col dir hDir (twoSourceTransferRootSlots r) q μ u hu hCharge
  let div (k : Fin (r+1)) := if k = 0 then (nativeDivisor D g j)⁻¹ else 1
  let X k := finiteWindowTransferWord w (col k) (dir k)
    (fun l => q ((twoSourceTransferRootSlots r).symm ⟨k,l⟩)) (μ k)
  have hInput (k : Fin (r+1)) : rescaleEven (div k) (X k) =
      Fin.cons (α := fun _ => Alg (irDim c L))
        (rescaleEven (nativeDivisor D g j)⁻¹ (J p.1)) (Y ∘ p.2) k := by
    refine Fin.cases ?_ (fun k => ?_) k
    · simp only [X, div, ite_true, Fin.cons_zero]
      rfl
    · have eqQ : (fun l : Fin (src k.succ) => q ((twoSourceTransferRootSlots r).symm ⟨k.succ,l⟩)) =
          Fin.elim0 := by
        funext l
        exact Fin.elim0 (show Fin 0 from l)
      dsimp only [X, div]
      rw [ite_eq_right (Fin.succ_ne_zero k), eqQ]
      change rescaleEven 1 (Y (p.2 k)) = Y (p.2 k)
      apply B.ext_elem
      intro v
      change (basis _).coord v (rescaleEven 1 (Y (p.2 k))) = (basis _).coord v (Y (p.2 k))
      rw [coord_rescaleEven, one_pow, one_mul]
  refine hTuple.trans ?_
  change (r.factorial : ℂ)⁻¹ * B.coord u (phiEmbed (gaussianCovarianceJointCumulant
    (Matrix.diagonal C) (fun k => splitAlg (substitute (rescaleEven (div k) (X k)))))) = _
  simp only [hInput, C]

/-- Assemble absolutely summable order rows on the next receiving mask.
The scalar is removed row by row, as in the native transfer itself. -/
theorem nativeReceivingTransfer_masked_hasSum_of_orderRows
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (x : Alg (irDim (packet7InitialRadius D) L))
    (hUV : ∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
      packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian g L N) ≠ 0)
    (hIR : ∀ k < j, nativeReceivingVacuum D g L k ≠ 0)
    {I : ℕ → Type} (row : ∀ r, I r → Alg (irDim (packet7InitialRadius D) L)) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let X := substitute (gmt20NativeShellInput P c L (nativeStepRatio D g j) (V j L))
    let C := nativeReceivingCovariance D g L j
    let J := substitute (rescaleEven (nativeDivisor D g j)⁻¹ x)
    let B := markedStepLogSeries (partialWick C) X J
    let Q := nativeReceivingLowModeProjection c L (j+1)
    let centered (v : Alg (irDim c L)) := v - algebraMap ℂ _ (scalarPart v)
    Summable (fun n => ‖scalarPart (stepLogCoefficient C X n)‖) →
    (∀ u, u.Nonempty → (∀ Z, (basis _).coord u (Q Z) = (basis _).coord u Z) →
      Summable (fun p : Σ r, I r => ‖(basis _).coord u (row p.1 p.2)‖) ∧
      ∀ r, HasSum (fun l => (basis _).coord u (row r l)) ((basis _).coord u (coeff r B))) →
    ∀ u, HasSum (fun p : Σ r, I r => (basis _).coord u (Q (centered (row p.1 p.2))))
      ((basis _).coord u (Q (nativeReceivingTransfer D g L j x))) := by
  intro c P V X C J B Q centered hVac hRows u
  have hZero : HasSum (fun _ : Σ r, I r => (0 : ℂ)) 0 := hasSum_zero
  by_cases hu : u.Nonempty
  · obtain ⟨a, ha, hQ⟩ := coord_receivingProjection c L (j+1) u
    rcases ha with h0 | h1
    · simpa only [Q, hQ, h0, zero_mul] using hZero
    · have hMask Z : (basis _).coord u (Q Z) = (basis _).coord u Z := by
        simpa only [Q, h1, one_mul] using hQ Z
      obtain ⟨hFin, hOrder⟩ := hRows u hu hMask
      have hNative := nativeTransfer_coord_hasSum_of_vacuumLog D g L j x hUV hIR hVac u hu
      have hAll := hFin.of_norm.hasSum
      have he := (hAll.sigma hOrder).unique hNative
      rw [hMask, ← he]
      refine hAll.congr_fun fun p => ?_
      rw [hMask, show centered (row p.1 p.2) = _ from rfl,
        map_sub, coord_algebraMap_of_nonempty hu, sub_zero]
  · have he : u = ∅ := Finset.not_nonempty_iff_eq_empty.mp hu
    subst u
    change HasSum (fun p : Σ r, I r => scalarPart (Q (centered (row p.1 p.2))))
      (scalarPart (Q (nativeReceivingTransfer D g L j x)))
    have hS : scalarPart (Q (nativeReceivingTransfer D g L j x)) = 0 :=
      (nativeReceivingLowModeProjection_scalarPart c L (j+1) _).trans
        (scalarPart_nativeReceivingTransfer D g L j x)
    rw [hS]
    simpa only [Q, centered, nativeReceivingLowModeProjection_scalarPart, map_sub,
      scalarPart_algebraMap, sub_self] using hZero

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
