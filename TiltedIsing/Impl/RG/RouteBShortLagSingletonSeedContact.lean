-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePlaneSeed
public import TiltedIsing.Impl.RG.RouteBShortLagSingletonContacts
import all TiltedIsing.Impl.RG.RouteBShortLagSingletonContacts
import TiltedIsing.Impl.RG.RouteBReferenceOrientedFourier
import TiltedIsing.Impl.RG.RouteBReferenceOrientedScalarRoots
import TiltedIsing.Impl.Reference.C3QuarticSeedPhysicalUnits

/-! # The singleton carry on the L4 seed -/

public section

open MeasureTheory TiltedIsing.Impl.Reference Packet7R1
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

private theorem seedSingleton_canonical_contact_of_carry
    (A : AdaptedInfraredCutoffData) (band g : ℝ) (cL : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (hb : 0 < band) (hbπ : 2 * band < Real.pi)
    (col : Fin 1 → Fin 3) (i : Fin 2) :
    let D := physicalNativeShellChart A
    let e : CoefficientRgEdge := (0, col 0)
    let α := planeColourOfLabel D ∘ (![jetBlackLabel i, jetWhiteLabel i] : Fin 2 → Fin 4)
    V.PinnedViaUV D →
    nativeDivisor D g 0 ≠ 0 →
    (∀ w, packet9InitialDensity D g w ≠ 0) →
    (routeBOrientedTaylorRun A band g cL V hfin).toPrimitive.sourceCarry 0 e i i = cL e.2 i →
    receiverAction D (prepared D g 0 (packet9RouteBReferencePlaneSeed D g cL V hfin)) col α 0 =
      receiverAction D (receiverContact D g (packet9ChiralityTransport D cL) 0) col α 0 := by
  classical
  intro D e α hPin hDiv hDen hCarry
  let c := packet9ChiralityTransport D cL
  have hC : c = fun r b => cL r (referenceLatticeOrientedFlavor D (if b then 0 else 1)) := by
    funext r b
    rw [show c = packet9ChiralityTransport D cL from rfl, packet9ChiralityTransport,
      packet9FlavorChiralityEquiv_symm]
  let B := prepared D g 0 (packet9RouteBReferencePlaneSeed D g cL V hfin)
  let W := receiverContact D g c 0
  let τ := Equiv.swap (0 : Fin 2) 1
  let χ := decide (referenceLatticeOrientedFlavor D i = 0)
  let γ := nativePositionLocalPairColors χ
  let σ := (infraredScale D.shell 0 : ℂ)
  let ζ := nativeDivisor D g 0
  let mass (u : Fin 1 → Bool) (β : Fin 2 → Bool × Bool) :=
    routeBReferenceUVMeasure D g V 2 1 (by decide) u β (hfin _ _ _ _ _) Set.univ
  let weight (u : Fin 1 → Bool) :=
    c (col 0) (u 0) / (σ * packet9InitialDensity D g (if u 0 then 1 else -1))
  let S (β : Fin 2 → Bool × Bool) := ∑ u, weight u * mass u β
  have hMass (β : Fin 2 → Bool × Bool) :
      B 2 1 (fun l => (β l, JetMultiIndex.zero)) col Set.univ = ζ⁻¹ * S β := by
    simp only [B, prepared, Nat.reduceDiv, pow_one, sub_zero]
    rw [packet9RouteBReferencePlaneSeed_apply D g cL V hfin (by decide) (by decide)]
    simp [ζ, nativeDivisor_eq_one_add_stepRatio, S, mass, weight, c, σ, smul_apply, smul_eq_mul]
  have hα : packet7C3SeedLabelEquiv D 2
      (fun l => referenceTorus_jetToLabel (![jetBlackLabel i, jetWhiteLabel i] l)) = α :=
    seedLabelEquiv_jetToLabel_eq_planeColour D _
  have hUV := routeBOrientedTaylorRun_sourceCarry_zeroTransfer A band g cL V hfin hb hbπ e i
    (fun u β k => (hPin 2 1 (by decide) u β k).1)
  simp only [hCarry, Fin.prod_univ_one] at hUV
  change cL e.2 i = ((1 + nativeStepRatio D g 0)⁻¹ * (packet7C3SeedPhysicalFactor D 2 : ℂ)) *
    (∑ π : Equiv.Perm (Fin 2), (π.sign : ℂ) *
      ∑ u, (-cL e.2 (referenceLatticeOrientedFlavor D (if u 0 then 0 else 1))) /
        (σ * packet9InitialDensity D g (if u 0 then 1 else -1)) *
        mass u ((packet7C3SeedLabelEquiv D 2
          (fun l => referenceTorus_jetToLabel (![jetBlackLabel i, jetWhiteLabel i] l))) ∘ π)) at hUV
  have hSigned :
      cL e.2 i = (ζ⁻¹ * σ) *
        (∑ π : Equiv.Perm (Fin 2), (π.sign : ℂ) * -S (α ∘ π)) := by
    simpa only [hα, ζ, nativeDivisor_eq_one_add_stepRatio, packet7C3SeedPhysicalFactor_two,
      ← packet7C3SeedScale_eq, S, weight, hC, e, σ,
      neg_div, neg_mul, Finset.sum_neg_distrib] using hUV
  have hPerm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, τ} := by
    dsimp [τ]
    decide
  have hNot : (1 : Equiv.Perm (Fin 2)) ∉ ({τ} : Finset _) := by
    dsimp [τ]
    decide
  have hSign : (τ.sign : ℂ) = -1 := by
    dsimp [τ]
    rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
    norm_num
  have hRead : σ * receiverAction D B col α 0 = -cL e.2 i := by
    rw [singletonAction_atZero_eq_mass_sub_swap, hMass, hMass, hSigned, hPerm,
      Finset.sum_insert hNot, Finset.sum_singleton, hSign]
    simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul]
    change σ * (ζ⁻¹ * S α - ζ⁻¹ * S (α ∘ τ)) =
      -(ζ⁻¹ * σ * (-S α + -1 * -S (α ∘ τ)))
    ring
  have hColour : α = γ ∘ τ := by
    funext l
    fin_cases l <;> simp [α, γ, τ, χ, planeColourOfLabel_black, planeColourOfLabel_white,
      packet7C3Chirality, nativePositionLocalPairColors, Function.comp_def]
  have hCol : (fun _ : Fin 1 => e.2) = col := by
    funext l
    rw [Subsingleton.elim l 0]
  have hAtom := routeBOrientedTaylorRun_receiverContact_eq_auxiliary
    A band g cL V hfin 0 e i hDiv
  have hCoef : (routeBPhaseZeroTaylorRun_negatedContacts A band g cL V hfin).source 0 e i i =
      -cL e.2 i := by
    change -(if i = i then cL e.2 i * packet7C3Density D g 0
      (packet7C3Chirality (referenceLatticeOrientedFlavor D i)) else 0) = _
    simp only [ite_true, packet7C3Density]
    rw [div_self (show packet7C3OutgoingDensity D g 0 _ ≠ 0 from hDen _), mul_one]
  have hAtom' : W 2 1 (fun l => (γ l, JetMultiIndex.zero)) col =
      VectorMeasure.dirac 0 (cL e.2 i / σ) := by
    unfold W
    dsimp only [σ]
    rw [hC, ← hCol, ← neg_neg (cL e.2 i), ← hCoef, packet7C3SeedScale_eq]
    exact hAtom
  have hRev : W 2 1 (fun l => ((γ ∘ τ) l, JetMultiIndex.zero)) col Set.univ = 0 := by
    have h (η : Bool) : (fun l => γ (τ l)) ≠ nativePositionLocalPairColors η := by
      intro he
      have := congrArg (fun f : Fin 2 → Bool × Bool => (f 0).2) he
      simp [γ, τ, nativePositionLocalPairColors] at this
    simp [W, receiverContact, nativePositionPrescribedMarkedContacts]
    have ht := h true
    have hf := h false
    split_ifs <;> (first | contradiction | simp)
  have hSwap : (γ ∘ τ) ∘ τ = γ := by
    funext l
    simp [τ, Function.comp_def]
  have hσ : σ ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_pos D.shell.dStar.property (by positivity)).ne'
  apply mul_left_cancel₀ hσ
  change σ * receiverAction D B col α 0 = σ * receiverAction D W col α 0
  rw [hRead, hColour, singletonAction_atZero_eq_mass_sub_swap]
  change -cL e.2 i = σ * ((W 2 1 (fun l => ((γ ∘ τ) l, JetMultiIndex.zero)) col) Set.univ -
    (W 2 1 (fun l => (((γ ∘ τ) ∘ τ) l, JetMultiIndex.zero)) col) Set.univ)
  rw [hSwap, hRev, hAtom']
  simp [σ, hσ, div_eq_mul_inv, mul_left_comm]

/-- The carry calibrates the prepared singleton at depth zero on the
same pinned family as the L4 seed. -/
theorem routeB_preparedSingletonContact_zero_of_pinnedCarry
    (A : AdaptedInfraredCutoffData) (band g : ℝ) (cL : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (hb : 0 < band) (hbπ : 2 * band < Real.pi)
    (col : Fin 1 → Fin 3) (α : Fin 2 → Bool × Bool) :
    let D := physicalNativeShellChart A
    let B := prepared D g 0 (packet9RouteBReferencePlaneSeed D g cL V hfin)
    V.PinnedViaUV D →
    nativeDivisor D g 0 ≠ 0 →
    (∀ w, packet9InitialDensity D g w ≠ 0) →
    (∀ (e : CoefficientRgEdge) i,
      (routeBOrientedTaylorRun A band g cL V hfin).toPrimitive.sourceCarry 0 e i i = cL e.2 i) →
    (∀ β : ReceiverLegs 2, ¬ PlaneFlavourNeutral D (Prod.fst ∘ β) →
      routeBReceiverAlternated B 2 1 β col = 0) →
    receiverAction D B col α 0 =
      receiverAction D (receiverContact D g (packet9ChiralityTransport D cL) 0) col α 0 := by
  classical
  intro D B hPin hDiv hDen hCarry hB
  let τ := Equiv.swap (0 : Fin 2) 1
  let W := receiverContact D g (packet9ChiralityTransport D cL) 0
  by_cases hn : PlaneFlavourNeutral D α
  · let a := labelOfColour D ∘ α
    have hA : planeColourOfLabel D ∘ a = α := by
      funext l
      exact planeColourOfLabel_labelOfColour D _
    obtain ⟨i, hi⟩ := neutralPair_lattice_orders a hn
    let b : Fin 2 → Fin 4 := ![jetBlackLabel i, jetWhiteLabel i]
    have hDiag : receiverAction D B col (planeColourOfLabel D ∘ b) 0 =
        receiverAction D W col (planeColourOfLabel D ∘ b) 0 :=
      seedSingleton_canonical_contact_of_carry A band g cL V hfin hb hbπ col i hPin hDiv hDen
        (hCarry (0, col 0) i)
    rw [← hA]
    rcases hi with hi | hi
    · rw [hi]
      exact hDiag
    · rw [hi]
      change receiverAction D B col ((planeColourOfLabel D ∘ b) ∘ τ) 0 =
        receiverAction D W col ((planeColourOfLabel D ∘ b) ∘ τ) 0
      have hSwap (U : SelectedPlaneWords) :
          receiverAction D U col ((planeColourOfLabel D ∘ b) ∘ τ) 0 =
            -receiverAction D U col (planeColourOfLabel D ∘ b) 0 := by
        rw [singletonAction_atZero_eq_mass_sub_swap, singletonAction_atZero_eq_mass_sub_swap]
        simp [τ, Function.comp_def, neg_sub]
      rw [hSwap B, hSwap W, hDiag]
  · rw [singletonAction_atZero_eq_zero_of_alternated_neutral D B col α hn hB,
      singletonAction_atZero_eq_mass_sub_swap]
    have hSwap : ¬ PlaneFlavourNeutral D (α ∘ τ) := by
      intro h
      exact hn ((Equiv.sum_comp τ (fun l => referenceFlavorCharge (labelOfColour D (α l)))).symm.trans h)
    rw [singletonContact_neutral D g _ 0 col (fun l => (α l, JetMultiIndex.zero)) hn,
      singletonContact_neutral D g _ 0 col (fun l => (α (τ l), JetMultiIndex.zero)) hSwap]
    simp

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
