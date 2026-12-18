-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOrientedFourier
public import TiltedIsing.Impl.RG.SelectedMarkedScalarWitness
import TiltedIsing.Impl.Reference.C3QuarticSeedPhysicalUnits
import TiltedIsing.Impl.Reference.W4B1LabelAtoms
import TiltedIsing.Impl.Reference.W4MarkedUVOrderPhase
import TiltedIsing.Impl.Reference.NativeSeedTransfer
import all TiltedIsing.Impl.RG.RouteBReferenceBareOneSourceMass

/-! # Normalization of the oriented ultraviolet carry -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open MeasureTheory

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51 Weak51.FiniteWindow.TwoRun Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The total mass of the opposite-chirality quadratic UV word vanishes
at each order, in either ordering of its two fields. -/
theorem routeB_markedUVOrders_opposite_pair_mass_eq_zero
    (D : AdaptedInfraredCutoffData) (w : ℤˣ) (χ t : Bool) (r : ℕ)
    (hχ : χ ≠ decide (w = 1)) :
    (markedUVOrders D w 2 (by decide) (fun l => (χ, if l = 0 then t else !t)) r) Set.univ = 0 := by
  let β : Fin 2 → Bool × Bool := fun l => (χ, if l = 0 then t else !t)
  let μ := markedUVOrders D w 2 (by decide) β r
  let c : Bool → ℂ := fun b => if b then -Complex.I else Complex.I
  have hPhase : c (decide (w = 1)) / (∏ l, if (β l).2 then c (β l).1 else 1) = -1 := by
    cases ht : t <;> cases hc : χ <;> cases hw : decide (w = 1) <;>
      simp_all [c, β, Fin.prod_univ_two, div_eq_mul_inv, Complex.inv_I, Complex.I_mul_I]
  have hRot := markedUVOrders_quarterTurn D w 2 (by decide) β r
  change (c (decide (w = 1)) / _) • μ.map (fun x l => (-(x l).2, (x l).1)) = μ at hRot
  rw [hPhase] at hRot
  have hm : Measurable (fun (x : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) l => (-(x l).2, (x l).1)) := by
    fun_prop
  have h := congrArg (fun v : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ => v Set.univ) hRot
  simp only [VectorMeasure.smul_apply, VectorMeasure.map_apply _ hm MeasurableSet.univ,
    Set.preimage_univ, smul_eq_mul, neg_one_mul] at h
  change μ Set.univ = 0
  linear_combination -h / 2

/-- The scalar evaluation cancels the initial native divisor and
density in the zero-transfer carry. The input conditions identify the
sampled signed mass and exclude the other source chirality. -/
theorem routeBSelectedOrientedCarry_eq_of_P250_signedMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ δ > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b),
      let A := movingNativeChart (P.O i.1 i.2)
      let D := packet7C3SelectedChart P i
      ∀ (g : ℝ), ‖(g : ℂ)‖ < δ → ∀ L₀, vacuumRatio D g L₀ →
      ∀ (b' : ℝ), 0 < b' → 2*b' < Real.pi →
      ∀ (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders)
        (hfin : ∀ f m hf χ α, (∑' n, (((g : ℂ) /
          (packet7C3Parameters D).discriminant)^n • V f m hf χ α n).variation Set.univ) ≠ ⊤)
        (e : CoefficientRgEdge) (k : Fin 2),
      let ω := referenceLatticeOrientedFlavor D k
      let w := packet7C3Chirality ω
      let χ : Fin 1 → Bool := fun _ => decide (w = 1)
      let K : Fin 2 → Bool × Bool := fun l => (χ 0, if l = 0 then true else false)
      let J : Fin 2 → Bool × Bool := fun l => (χ 0, if l = 0 then false else true)
      let mass (u : Fin 1 → Bool) (β : Fin 2 → Bool × Bool) :=
        routeBReferenceUVMeasure D g V 2 1 (by decide) u β (hfin 2 1 (by decide) u β) Set.univ
      (∀ u β n, ∀ᵐ x ∂(V 2 1 (by decide) u β n).variation, x (.inl 0) = 0) →
      (∀ u, u ≠ χ → mass u K = 0 ∧ mass u J = 0) →
      mass χ K - mass χ J =
        1 + ∑' n : ℕ, ((g : ℂ) / (packet7C3Parameters D).discriminant)^(n+1) *
          ((markedUVOrders D w 2 (by decide) K (n+1)) Set.univ -
             (markedUVOrders D w 2 (by decide) J (n+1)) Set.univ) →
      (routeBOrientedTaylorRun A b' g c V hfin).toPrimitive.sourceCarry 0 e k k = c e.2 k := by
  classical
  obtain ⟨δ, hδ, hScalar⟩ := selectedNativeUVMarkedScalarEvaluation_on_disc P
  refine ⟨δ, hδ, ?_⟩
  intro i A D g hg L₀ hVac b' hb hbπ c V hfin e k ω w χ K J mass hp hOther hMass
  have hUV : mass χ K - mass χ J = nativeDivisor D g 0 * Weak51.packet9InitialDensity D g w :=
    hMass.trans (hScalar i g hg L₀ hVac w).symm
  let a : Fin 2 → JetLeg := fun l => (![jetBlackLabel k, jetWhiteLabel k] l, JetMultiIndex.zero)
  let α := packet7C3SeedLabelEquiv D 2 (fun l => referenceTorus_jetToLabel (a l).1)
  let swap := Equiv.swap (0 : Fin 2) 1
  have hα : α = J := by
    change packet7C3SeedLabelEquiv D 2 (referenceTorus_jetToLabel ∘
      (![jetBlackLabel k, jetWhiteLabel k] : Fin 2 → Fin 4)) = J
    rw [seedLabelEquiv_jetToLabel_eq_planeColour]
    funext l
    fin_cases l <;> simp [a, χ, J, w, ω, planeColourOfLabel_black, planeColourOfLabel_white]
  have hSwap : J ∘ swap = K := by
    funext l
    fin_cases l <;> simp [J, K, swap, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hIndex : referenceLatticeOrientedFlavor D (if χ 0 then 0 else 1) = k := by
    have hk (u : Fin 2) : (if packet7C3Chirality u = 1 then (0 : Fin 2) else 1) = u := by
      fin_cases u <;> decide
    simpa only [χ, w, decide_eq_true_eq, hk, ω] using referenceLatticeOrientedFlavor_involutive D k
  let weight (u : Fin 1 → Bool) :=
    -c e.2 (referenceLatticeOrientedFlavor D (if u 0 then 0 else 1)) /
      ((infraredScale D.shell 0 : ℂ) * Weak51.packet9InitialDensity D g (if u 0 then 1 else -1))
  have hSumK : (∑ u, weight u * mass u K) = weight χ * mass χ K := by
    rw [Finset.sum_eq_single χ]
    · intro u _ hu
      rw [(hOther u hu).1, mul_zero]
    · simp
  have hSumJ : (∑ u, weight u * mass u J) = weight χ * mass χ J := by
    rw [Finset.sum_eq_single χ]
    · intro u _ hu
      rw [(hOther u hu).2, mul_zero]
    · simp
  have hScale : packet7C3SeedPhysicalFactor D 2 = infraredScale D.shell 0 :=
    (packet7C3SeedPhysicalFactor_two D).trans (packet7C3SeedScale_eq D).symm
  have hCarry := routeBOrientedTaylorRun_sourceCarry_zeroTransfer A b' g c V hfin hb hbπ e k hp
  simp only [Fin.prod_univ_one] at hCarry
  change _ = ((nativeDivisor D g 0)⁻¹ * (packet7C3SeedPhysicalFactor D 2 : ℂ)) *
    (∑ π : Equiv.Perm (Fin 2), (Equiv.Perm.sign π : ℂ) * ∑ u, weight u * mass u (α ∘ π)) at hCarry
  rw [hCarry, hα, bareSource_twoPerms, Finset.sum_insert, Finset.sum_singleton]
  · change _ * ((Equiv.Perm.sign (Equiv.refl (Fin 2)) : ℂ) * (∑ u, weight u * mass u J) +
      (swap.sign : ℂ) * (∑ u, weight u * mass u (J ∘ swap))) = _
    have hsgn : (swap.sign : ℂ) = -1 := by
      dsimp only [swap]
      rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
      norm_num
    rw [hSwap, hSumJ, hSumK, hsgn, Equiv.Perm.sign_refl]
    simp only [Units.val_one, Int.cast_one, one_mul]
    rw [show weight χ * mass χ J + (-1 : ℂ) * (weight χ * mass χ K) =
        -weight χ * (mass χ K - mass χ J) by ring, hUV, hScale]
    have hChirality (l : Fin 2) : (if decide (packet7C3Chirality l = 1) then (1 : ℤˣ) else -1) =
        packet7C3Chirality l := by
      fin_cases l <;> decide
    have hw : (if χ 0 then (1 : ℤˣ) else -1) = w := hChirality ω
    have hσ : (infraredScale D.shell 0 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_pos D.shell.dStar.property (by positivity)).ne'
    have hd := nativeDivisor_ne_zero_of_stepRatio_le D (g : ℂ) 0 (hVac.1.1.trans (by norm_num))
    unfold weight
    rw [hIndex, hw]
    field_simp [hd, hσ, hVac.2.2 w] <;> ring
  · simp only [Finset.mem_singleton]
    intro h
    have h0 := congrArg (fun f : Fin 2 ≃ Fin 2 => f 0) h
    simp [Equiv.swap_apply_left] at h0

end TiltedIsing.Impl.RG.Packet3
