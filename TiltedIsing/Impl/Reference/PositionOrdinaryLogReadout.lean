-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellSectorReadout
public import TiltedIsing.Impl.Reference.NativeSuccessorMaskedOrdinary
public import TiltedIsing.Impl.Reference.SelectedOrdinarySuccessor
public import TiltedIsing.Impl.Reference.PositionKineticAtoms
import Mathlib.Tactic

/-! # The ordinary cumulant series of the torus shell is the native log update

For the ordinary sector, the tuple cumulant reads of the position-space
shell rows sum, order by order, to the masked coordinate of the native
connected logarithmic coefficient of the depth-`j` shell input, provided
the incoming words reconstruct that input on the receiving mask. Summed
over the orders, with the outgoing field division and the kinetic
subtraction, they give the coordinate of the next shell input. -/

public section

open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Every slot of a zero-source tuple is ordinary. -/
theorem nativePositionTupleSector_zero {r : ℕ} (k : Fin (r+1)) :
    nativePositionTupleSector 0 k = 0 := by
  cases k using Fin.cases <;> rfl

/-- Zero-source tuples are ordered tuples of ordinary labels. -/
@[expose] def nativePositionOrdinaryTupleEquiv (I : Fin 2 → Type*) (r : ℕ) :
    NativePositionShellTuple I 0 r ≃ (Fin (r+1) → I 0) :=
  Equiv.piCongrRight fun k => Equiv.cast (congrArg I (nativePositionTupleSector_zero k))

private theorem cast_word_eq {I : Fin 2 → Type*} {β : Type*}
    (W : ∀ n, I n → β) {n : Fin 2} (h : n = 0) (x : I n) :
    W n x = W 0 (cast (congrArg I h) x) := by
  subst h; rfl

/-- **Ordinary cumulant reads, order by order.** If the incoming ordinary
words reconstruct the depth-`j` native shell input on the receiving
mask, coordinatewise and absolutely, then for every masked read the
tuple cumulant reads of order `r` sum to the read of the native
logarithmic coefficient of order `r+1`. -/
theorem nativePositionOrdinaryCumulantRead_hasSum
    {I : Fin 2 → Type} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (U : NativePositionWords labels) (r : ℕ) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let A := gmt20NativeShellInput P c L (nativeStepRatio D g j) (V j L)
    let Q := nativeReceivingLowModeProjection c L j
    let b := basis (irDim c L)
    let a : ℂ := (Real.sqrt ((c/2)^3 * P.sqrtDisc) : ℂ)⁻¹
    let Y := fun i : I 0 => nativeSuccessorPairedJetWord c L (c/2*L) a
      (labels.colors 0 i) (labels.directions 0 i) (U 0 i)
    (∀ v, Summable fun i => ‖b.coord v (Q (Y i))‖) →
    (∀ v, HasSum (fun i => b.coord v (Q (Y i))) (b.coord v (Q A))) →
    ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ X, read (Q X) = read X) →
      HasSum (fun p : NativePositionShellTuple I 0 r =>
          nativePositionTupleCumulantRead labels D g j L U 0 p read)
        (read (stepLogCoefficient (nativeReceivingCovariance D g L j) (substitute A) (r+1))) := by
  intro c P V A Q b a Y hYs hY read hRead
  have h := nativeOrdinaryOrder_hasSum_of_maskedRows (I := I 0) D g L j (r+1) Y hYs hY read hRead
  let e := nativePositionOrdinaryTupleEquiv I r
  refine ((e.hasSum_iff).mpr h).congr_fun fun p => ?_
  have hIn : (fun k => splitAlg (substitute (nativeSuccessorPairedJetWord c L (c/2*L) a
      (labels.colors _ (p k)) (labels.directions _ (p k)) (U _ (p k))))) =
      fun k => splitAlg (substitute (Y (e p k))) := by
    funext k
    exact congrArg (fun Z => splitAlg (substitute Z)) (cast_word_eq
      (fun n x => nativeSuccessorPairedJetWord c L (c/2*L) a
        (labels.colors n x) (labels.directions n x) (U n x))
      (nativePositionTupleSector_zero k) (p k))
  simp only [nativePositionTupleCumulantRead, nativePositionTupleSector_zero, ite_true,
    one_pow, Finset.prod_const_one, mul_one, Function.comp_apply]
  rw [hIn]
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
  push_cast
  ring

/-- **The ordinary cumulant series is the next shell input.** On the
guarded native run with summable scalar logarithm, if the incoming
ordinary words reconstruct the depth-`j` shell input on the receiving
mask, then for every nonempty masked coordinate the field-divided tuple
cumulant reads are summable over the orders, and their sum minus the
divided kinetic coordinate is the coordinate of the shell input at
depth `j+1`. -/
theorem nativePositionOrdinaryCumulantSeries_eq_shellInput
    {I : Fin 2 → Type} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (U : NativePositionWords labels)
    (hUV : ∀ᶠ N : ℤ in Filter.atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
      packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian g L N) ≠ 0)
    (hIR : ∀ k < j, nativeReceivingVacuum D g L k ≠ 0) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let A := gmt20NativeShellInput P c L (nativeStepRatio D g j) (V j L)
    let Q := nativeReceivingLowModeProjection c L j
    let b := basis (irDim c L)
    let a : ℂ := (Real.sqrt ((c/2)^3 * P.sqrtDisc) : ℂ)⁻¹
    let Y := fun i : I 0 => nativeSuccessorPairedJetWord c L (c/2*L) a
      (labels.colors 0 i) (labels.directions 0 i) (U 0 i)
    let z := nativeStepRatio D g (j+1)
    let ζ := nativeDivisor D g (j+1)
    let K := localQuadratic c L (fun _ => 0) (fun w =>
      (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc))
    Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j)
      (substitute A) n)‖) →
    (∀ v, Summable fun i => ‖b.coord v (Q (Y i))‖) →
    (∀ v, HasSum (fun i => b.coord v (Q (Y i))) (b.coord v (Q A))) →
    ∀ u : Finset (Fin (4 * irDim c L)), u.Nonempty → (∀ X, b.coord u (Q X) = b.coord u X) →
      Summable (fun r => ∑' p : NativePositionShellTuple I 0 r,
          ζ⁻¹ ^ (u.card/2) * nativePositionTupleCumulantRead labels D g j L U 0 p (b.coord u)) ∧
      (∑' r, ∑' p : NativePositionShellTuple I 0 r,
          ζ⁻¹ ^ (u.card/2) * nativePositionTupleCumulantRead labels D g j L U 0 p (b.coord u)) -
        ζ⁻¹ ^ (u.card/2) * b.coord u K =
      b.coord u (gmt20NativeShellInput P c L z (V (j+1) L)) := by
  intro c P V A Q b a Y z ζ K hVac hYs hY u hu hMask
  obtain ⟨-, hSucc⟩ := nativeOrdinarySuccessor_coord_hasSum_of_vacuumLog D g L j hUV hIR hVac
  obtain ⟨-, ha⟩ := hSucc u hu
  have hζ : ζ = 1 + z := rfl
  have hs (r : ℕ) : (∑' p : NativePositionShellTuple I 0 r,
      ζ⁻¹ ^ (u.card/2) * nativePositionTupleCumulantRead labels D g j L U 0 p (b.coord u)) =
      ζ⁻¹ ^ (u.card/2) * b.coord u
        (stepLogCoefficient (nativeReceivingCovariance D g L j) (substitute A) (r+1)) := by
    rw [tsum_mul_left,
      (nativePositionOrdinaryCumulantRead_hasSum labels D g j L U r hYs hY (b.coord u) hMask).tsum_eq]
  have hK : HasSum (fun n : ℕ => if n = 0 then ζ⁻¹ ^ (u.card/2) * b.coord u K else 0)
      (ζ⁻¹ ^ (u.card/2) * b.coord u K) := hasSum_ite_eq 0 _
  have hS : HasSum (fun r => ∑' p : NativePositionShellTuple I 0 r,
      ζ⁻¹ ^ (u.card/2) * nativePositionTupleCumulantRead labels D g j L U 0 p (b.coord u))
      (b.coord u (gmt20NativeShellInput P c L z (V (j+1) L)) +
        ζ⁻¹ ^ (u.card/2) * b.coord u K) := by
    refine (ha.add hK).congr_fun fun r => ?_
    rw [hs r, hζ]
    split_ifs <;> ring
  exact ⟨hS.summable, by rw [hS.tsum_eq]; ring⟩

/-- **Ordinary sector of the torus shell step.** On the activity range of
the incoming sector masses, for outgoing rows of finite mass, on the
guarded native run with summable scalar logarithm, and when the incoming
ordinary words reconstruct the depth-`j` shell input on the receiving
mask, the masked receiving reads of the ordinary rows of the native
torus shell are absolutely summable to the coordinate of the shell input
at depth `j+1`, on every translation-neutral coordinate without scalar
part. -/
theorem selectedPositionTorusShellRows_ordinary_hasSum_shellInput
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (M : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart M i
      let c := packet7InitialRadius D
      let R := ((2 : ℝ)^j)⁻¹
      let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < c/2*L)] [Fact (0 < R*(c/2*L))] [Fact (0 < (R/2)*(c/2*L))] (κ : ℝ),
        0 < κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type} (labels : NativePositionWordLabels I)
        (U : NativePositionWords labels) (a₀ A : ℝ), 0 < a₀ → 0 < A → a₀ + A/4 ≤ A →
      Γ ≤ (A/4)^2 → a₀ + 4 * Real.sqrt Γ ≤ A →
      (∀ n i k, (labels.directions n i k).length ≤ 2) →
      let T := c/2*L
      let spatial (n : Fin 2) (i : I n)
          (Y : MeasureTheory.VectorMeasure ((Fin (labels.degree n i) ⊕ Fin n.val) → ℝ × ℝ) ℂ) :=
        ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (R • y) ∂Y.variation
      (∀ n i, spatial n i (U n i) < ⊤) →
      let d (n : Fin 2) := if n = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
      let price (n : Fin 2) (i : I n)
          (Y : MeasureTheory.VectorMeasure ((Fin (labels.degree n i) ⊕ Fin n.val) → ℝ × ℝ) ℂ) :=
        nativeJetMass T κ A R R (labels.directions n i) (d n ^ (labels.degree n i/2) • Y)
      (∀ n, (∑' i, price n i (U n i)) < ⊤) →
      ENNReal.ofReal θ * (∑' i, price 0 i (U 0 i)) ≤ 1/2 →
      ∀ (ρ : ℝ), 0 < ρ →
      let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      let rows := nativePositionShellRowsT_withContacts labels D g j L U
      nativeJetFamilyMass (new.degree 0) T κ ρ (R/2) (R/2) (new.directions 0) (rows 0) < ⊤ →
      let V := gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g
      let X := gmt20NativeShellInput (packet7C3Parameters D) c L (nativeStepRatio D g j) (V j L)
      let Q := nativeReceivingLowModeProjection c L j
      let b := basis (irDim c L)
      let Y := fun i : I 0 => nativeSuccessorPairedJetWord c L T a
        (labels.colors 0 i) (labels.directions 0 i) (U 0 i)
      (∀ᶠ N : ℤ in Filter.atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
        packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) →
      (∀ k < j, nativeReceivingVacuum D g L k ≠ 0) →
      Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j)
        (substitute X) n)‖) →
      (∀ v, Summable fun i => ‖b.coord v (Q (Y i))‖) →
      (∀ v, HasSum (fun i => b.coord v (Q (Y i))) (b.coord v (Q X))) →
      ∀ u : Finset (Fin (4*irDim c L)),
      b.coord u 1 = 0 →
      (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1) →
      (∀ Z, b.coord u (Q Z) = b.coord u Z) →
      HasSum (fun l => b.coord u (Q (nativeSuccessorPairedJetWord c L T a (new.colors 0 l)
          (new.directions 0 l) (rows 0 l))))
        (b.coord u (gmt20NativeShellInput (packet7C3Parameters D) c L
          (nativeStepRatio D g (j+1)) (V (j+1) L))) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hSector⟩ := selectedPositionTorusShellRows_maskedRead_hasSum.{0} M
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j D c R a hz L hL _ _ _ κ hκ hcap I labels U a₀ A ha₀ hA hRes hGram hRes' hDirs
    T spatial hU d price hE hSmall ρ hρ new rows hOut V X Q b Y hUV hIR hVac hYs hY u hRead1
    hNeutral hMask
  obtain ⟨-, hHas⟩ := hSector i g j hz hL κ hκ hcap labels U a₀ A ha₀ hA hRes hGram hRes' hDirs
    hU hE hSmall 0 ρ hρ hOut u hRead1 hNeutral hMask
  have hu : u.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    rw [← basis_empty, coord_basis] at hRead1
    simp at hRead1
  obtain ⟨-, hSeries⟩ := nativePositionOrdinaryCumulantSeries_eq_shellInput labels D g j L U
    hUV hIR hVac hYs hY u hu hMask
  have hKin := nativePositionKineticAtoms_coord_eq D g j hL u hNeutral
  simp only [ite_true] at hHas
  convert hHas using 1
  rw [← hSeries, hKin]

end TiltedIsing.Impl.Reference.Packet7R1
