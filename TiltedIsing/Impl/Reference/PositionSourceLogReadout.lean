-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionOrdinaryLogReadout
public import TiltedIsing.Impl.Reference.NativeSuccessorOrders
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import Mathlib.Tactic

/-! # The source cumulant series of the torus shell is the native log insertion

For the one-source sector, the tuple cumulant reads of the position-space
shell rows sum, order by order, to the masked coordinate of the marked
connected logarithmic coefficient of the depth-`j` shell input and the
field-divided depth-`j` source potential, provided the incoming ordinary
and source words reconstruct them on the receiving mask. Summed over the
orders they give the coordinate of the source potential at depth `j+1`. -/

public section

open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock PowerSeries

private theorem coord_rescaleEven' {m : ℕ} (a : ℂ) (X : Alg m)
    (S : Finset (Fin (4 * m))) :
    (basis m).coord S (rescaleEven a X) = a ^ (S.card / 2) * (basis m).coord S X := by
  have h : (basis m).coord S ∘ₗ rescaleEven a =
      (a ^ (S.card / 2)) • (basis m).coord S := by
    apply (basis m).ext
    intro U
    simp only [LinearMap.comp_apply, rescaleEven, Module.Basis.constr_basis,
      LinearMap.smul_apply, map_smul, smul_eq_mul, Module.Basis.coord_apply]
    by_cases h : S = U
    · subst U
      simp
    · simp [Module.Basis.repr_self, Finsupp.single_eq_of_ne h]
  exact congrArg (fun F : Alg m →ₗ[ℂ] ℂ => F X) h

/-- A field division acts on a word of a single exterior degree as a
scalar. -/
theorem rescaleEven_nativeSuccessorPairedJetWord_eq_smul {f m : ℕ} (c L T : ℝ) [Fact (0 < T)]
    (a ζ : ℂ) (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (V : MeasureTheory.VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) :
    rescaleEven ζ (nativeSuccessorPairedJetWord c L T a β dirs V) =
      ζ ^ (f/2) • nativeSuccessorPairedJetWord c L T a β dirs V := by
  apply (basis _).ext_elem
  intro u
  rw [← Module.Basis.coord_apply, ← Module.Basis.coord_apply, coord_rescaleEven', map_smul,
    smul_eq_mul]
  by_cases hu : u.card = f
  · rw [hu]
  · rw [nativeSuccessorPairedJetWord_coord_eq_zero_of_card_ne c L T a β dirs V hu, mul_zero,
      mul_zero]

private theorem cumulantRead_cons_smul {m n : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (read : Alg m →ₗ[ℂ] ℂ) (κ : ℂ) (Z : Alg m) (Y : Fin n → Alg m) :
    read (phiEmbed (gaussianCovarianceJointCumulant C (fun i => splitAlg (substitute
      (Fin.cons (α := fun _ => Alg m) (κ • Z) Y i))))) =
    κ * read (phiEmbed (gaussianCovarianceJointCumulant C (fun i => splitAlg (substitute
      (Fin.cons (α := fun _ => Alg m) Z Y i))))) := by
  rw [← centeredCumulantTest_apply, ← centeredCumulantTest_apply]
  have h : (Fin.cons (α := fun _ => Alg m) (κ • Z) Y) =
      Function.update (Fin.cons (α := fun _ => Alg m) Z Y) 0 (κ • Z) := by
    rw [Fin.update_cons_zero]
  have h₀ : Function.update (Fin.cons (α := fun _ => Alg m) Z Y) 0 Z =
      Fin.cons (α := fun _ => Alg m) Z Y := by
    rw [Fin.update_cons_zero]
  rw [h, MultilinearMap.map_update_smul, h₀, smul_eq_mul]

/-- **Source cumulant reads, order by order.** If the incoming ordinary
and source words reconstruct the depth-`j` shell input and source
potential on the receiving mask, coordinatewise and absolutely, then for
every masked read the one-source tuple cumulant reads of order `r` sum
to the read of the marked logarithmic coefficient of order `r`. -/
theorem nativePositionSourceCumulantRead_hasSum
    {I : Fin 2 → Type} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (U : NativePositionWords labels) (r : ℕ) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let A := gmt20NativeShellInput P c L (nativeStepRatio D g j) (V j L)
    let S := gmt20NativeSourcePotential P packet7C3UVProfile c packet7Gaussian g w w j L
    let Q := nativeReceivingLowModeProjection c L j
    let b := basis (irDim c L)
    let a : ℂ := (Real.sqrt ((c/2)^3 * P.sqrtDisc) : ℂ)⁻¹
    let Y := fun i : I 0 => nativeSuccessorPairedJetWord c L (c/2*L) a
      (labels.colors 0 i) (labels.directions 0 i) (U 0 i)
    let Z := fun i : I 1 => nativeSuccessorPairedJetWord c L (c/2*L) a
      (labels.colors 1 i) (labels.directions 1 i) (U 1 i)
    (∀ v, Summable fun i => ‖b.coord v (Q (Y i))‖) →
    (∀ v, HasSum (fun i => b.coord v (Q (Y i))) (b.coord v (Q A))) →
    (∀ v, Summable fun i => ‖b.coord v (Q (Z i))‖) →
    (∀ v, HasSum (fun i => b.coord v (Q (Z i))) (b.coord v (Q S))) →
    ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ X, read (Q X) = read X) →
      HasSum (fun p : NativePositionShellTuple I 1 r =>
          nativePositionTupleCumulantRead labels D g j L U 1 p read)
        (read (coeff r (markedStepLogSeries (partialWick (nativeReceivingCovariance D g L j))
          (substitute A) (substitute (rescaleEven (nativeDivisor D g j)⁻¹ S))))) := by
  intro c P V A S Q b a Y Z hYs hY hZs hZ read hRead
  have h := nativeMarkedOrder_hasSum_of_maskedRows (I := I 0) (H := I 1) D g w L j r Y Z
    hYs hY hZs hZ read hRead
  let e := (Fin.consEquiv (fun i : Fin (r+1) => I (nativePositionTupleSector 1 i))).symm
  refine ((e.hasSum_iff).mpr h).congr_fun fun p => ?_
  have hIn : (fun k => splitAlg (substitute (nativeSuccessorPairedJetWord c L (c/2*L) a
      (labels.colors _ (p k)) (labels.directions _ (p k)) (U _ (p k))))) =
      fun k => splitAlg (substitute (Fin.cons (α := fun _ => Alg (irDim c L)) (Z (p 0))
        (Y ∘ Fin.tail p) k)) := by
    funext k
    refine Fin.cases ?_ (fun k => ?_) k <;> rfl
  have hDiv : rescaleEven (nativeDivisor D g j)⁻¹ (Z (p 0)) =
      (nativeDivisor D g j)⁻¹ ^ (labels.degree 1 (p 0) / 2) • Z (p 0) :=
    rescaleEven_nativeSuccessorPairedJetWord_eq_smul c L (c/2*L) a _ _ _ _
  have hProd : (∏ k : Fin (r+1),
      (if nativePositionTupleSector 1 k = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹) ^
        (labels.degree _ (p k) / 2)) =
      (nativeDivisor D g j)⁻¹ ^ (labels.degree 1 (p 0) / 2) := by
    rw [Fin.prod_univ_succ]
    simp [nativePositionTupleSector]
  change nativePositionTupleCumulantRead labels D g j L U 1 p read =
    (r.factorial : ℂ)⁻¹ * read (phiEmbed (gaussianCovarianceJointCumulant
      (Matrix.diagonal (nativeReceivingCovariance D g L j)) fun i => splitAlg (substitute
        (Fin.cons (α := fun _ => Alg (irDim c L)) (rescaleEven (nativeDivisor D g j)⁻¹ (Z (p 0)))
          (Y ∘ Fin.tail p) i))))
  rw [hDiv, cumulantRead_cons_smul]
  simp only [nativePositionTupleCumulantRead, hProd]
  rw [hIn]
  simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false, one_mul]
  ring

/-- **Source sector of the torus shell step.** On the activity range of
the incoming sector masses, for outgoing rows of finite mass, on the
guarded native run with summable scalar logarithm, and when the incoming
ordinary and source words reconstruct the depth-`j` shell input and
source potential on the receiving mask, the masked receiving reads of
the source rows of the native torus shell are absolutely summable to the
coordinate of the source potential at depth `j+1`, on every
translation-neutral coordinate without scalar part. -/
theorem selectedPositionTorusShellRows_source_hasSum_sourcePotential
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (M : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ) (j : ℕ),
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
      nativeJetFamilyMass (new.degree 1) T κ ρ (R/2) (R/2) (new.directions 1) (rows 1) < ⊤ →
      let V := gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g
      let X := gmt20NativeShellInput (packet7C3Parameters D) c L (nativeStepRatio D g j) (V j L)
      let S := gmt20NativeSourcePotential (packet7C3Parameters D) packet7C3UVProfile c
        packet7Gaussian g w w
      let Q := nativeReceivingLowModeProjection c L j
      let b := basis (irDim c L)
      let Y := fun i : I 0 => nativeSuccessorPairedJetWord c L T a
        (labels.colors 0 i) (labels.directions 0 i) (U 0 i)
      let Z := fun i : I 1 => nativeSuccessorPairedJetWord c L T a
        (labels.colors 1 i) (labels.directions 1 i) (U 1 i)
      (∀ᶠ N : ℤ in Filter.atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
        packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) →
      (∀ k < j, nativeReceivingVacuum D g L k ≠ 0) →
      Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j)
        (substitute X) n)‖) →
      (∀ v, Summable fun i => ‖b.coord v (Q (Y i))‖) →
      (∀ v, HasSum (fun i => b.coord v (Q (Y i))) (b.coord v (Q X))) →
      (∀ v, Summable fun i => ‖b.coord v (Q (Z i))‖) →
      (∀ v, HasSum (fun i => b.coord v (Q (Z i))) (b.coord v (Q (S j L)))) →
      ∀ u : Finset (Fin (4*irDim c L)),
      b.coord u 1 = 0 →
      (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1) →
      (∀ Z, b.coord u (Q Z) = b.coord u Z) →
      HasSum (fun l => b.coord u (Q (nativeSuccessorPairedJetWord c L T a (new.colors 1 l)
          (new.directions 1 l) (rows 1 l))))
        (b.coord u (S (j+1) L)) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hSector⟩ := selectedPositionTorusShellRows_maskedRead_hasSum.{0} M
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g w j D c R a hz L hL _ _ _ κ hκ hcap I labels U a₀ A ha₀ hA hRes hGram hRes' hDirs
    T spatial hU d price hE hSmall ρ hρ new rows hOut V X S Q b Y Z hUV hIR hVac hYs hY hZs hZ u
    hRead1 hNeutral hMask
  obtain ⟨-, hHas⟩ := hSector i g j hz hL κ hκ hcap labels U a₀ A ha₀ hA hRes hGram hRes' hDirs
    hU hE hSmall 1 ρ hρ hOut u hRead1 hNeutral hMask
  have hu : u.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    rw [← basis_empty, coord_basis] at hRead1
    simp at hRead1
  have hSucc := nativeSourceSuccessor_coord_hasSum_of_vacuumLog D g w L j hUV hIR hVac u hu
  have hOrd (r : ℕ) := (nativePositionSourceCumulantRead_hasSum labels D g w j L U r hYs hY hZs hZ
    (b.coord u) hMask).tsum_eq
  convert hHas using 1
  rw [Finset.sum_eq_zero fun l _ => by
    rw [show nativePositionKineticContacts _ g (j+1) 1 l = 0 from rfl, mul_zero], sub_zero]
  simp only [ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), inv_one, one_pow, one_mul]
  exact hSucc.tsum_eq.symm.trans (tsum_congr fun r => (hOrd r).symm)

end TiltedIsing.Impl.Reference.Packet7R1
