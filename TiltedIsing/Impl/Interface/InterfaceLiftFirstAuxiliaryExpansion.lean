-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryAbsoluteBudget
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryReference
import TiltedIsing.Impl.Interface.ContactVariation
import TiltedIsing.Impl.Interface.InterfaceMarkedGasSignedExp

/-! # Exact exponential expansion for one lift-first auxiliary history -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge
open scoped Classical symmDiff
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)
  (X : AuxiliaryInterfaceHistory (U.sectorEquiv s))
  (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))

private def liftFirstContactFaces
    (J : Finset (AuxiliaryLiftFirstNormalizedBlock (U.sectorEquiv s))) :
    Finset (U.family.Plaquette (some s)) :=
  interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s)) ∆
    J.biUnion (auxiliaryLiftFirstNormalizedBlockChange U s)

private theorem liftFirstInteractionWeight_summable_fiber (t : ℝ) (ht : U.threshold ≤ t)
    (V : AuxiliaryLiftFirstInteractionSupport hS X) :
    Summable (fun x : U.family.Label (some s) => auxiliaryLiftFirstInteractionWeight U s t (V, x)) := by
  unfold auxiliaryLiftFirstInteractionWeight auxiliaryLiftFirstNormalizedInteractionWeight interfacePerturbedMobiusCoefficient
  simp only [Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  apply summable_sum
  intro J _
  have h := (interfaceContactVariation U.family U.normC U.normc U.threshold
    U.normC_pos U.normc_pos U.threshold_pos U.contactNormBound t ht (some s)
    (fun _ => True) (fun _ => True) (liftFirstContactFaces U s J)
    (liftFirstContactFaces U s J)).2.2.2.2.2.1
  apply (h.mul_left ((((-1 : ℤ) ^ (V.1.card - J.card) : ℤ) : ℝ))).congr
  intro x
  rw [restrictedContactTerm, ite_eq_left trivial, auxiliaryLiftFirstNormalizedContact, contactIndicator, liftFirstContactFaces]
  split_ifs <;> push_cast <;> ring

/-- The total activity of the interaction marks over one actual history converges absolutely
and equals its contact-energy increment from the reference. -/
theorem auxiliaryLiftFirstInteractionWeight_sum (t : ℝ) (ht : U.threshold ≤ t) :
    Summable (fun m : AuxiliaryLiftFirstInteractionMark U s X hS => |auxiliaryLiftFirstInteractionWeight U s t m|) ∧
      (∑' m : AuxiliaryLiftFirstInteractionMark U s X hS, auxiliaryLiftFirstInteractionWeight U s t m) =
        interfacePerturbedEnergy U s t X.history.interface -
          interfacePerturbedEnergy U s t (auxiliaryReference (U.sectorEquiv s)) := by
  let W : AuxiliaryLiftFirstInteractionMark U s X hS → ℝ := auxiliaryLiftFirstInteractionWeight U s t
  have hs : Summable (fun m : AuxiliaryLiftFirstInteractionMark U s X hS => |W m|) :=
    (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
      ⟨fun V => (liftFirstInteractionWeight_summable_fiber U s X hS t ht V).abs,
        Summable.of_finite⟩
  refine ⟨hs, ?_⟩
  let swap := Equiv.prodComm (U.family.Label (some s)) (AuxiliaryLiftFirstInteractionSupport hS X)
  have hswap : Summable (fun p : U.family.Label (some s) × AuxiliaryLiftFirstInteractionSupport hS X =>
      W (p.2, p.1)) := (swap.summable_iff).mpr hs.of_abs
  have hreindex : (∑' m, W m) =
      ∑' x : U.family.Label (some s), ∑' V : AuxiliaryLiftFirstInteractionSupport hS X, W (V, x) :=
    (swap.tsum_eq W).symm.trans (hswap.tsum_prod' (fun _ => Summable.of_finite))
  change (∑' m, W m) = _
  rw [hreindex]
  have hrow (x : U.family.Label (some s)) :
      (∑' V : AuxiliaryLiftFirstInteractionSupport hS X, W (V, x)) =
        restrictedContactTerm U.family t (some s) (fun _ => True)
          (interfacePerturbedContactFaces U s X.history.interface) x -
        restrictedContactTerm U.family t (some s) (fun _ => True)
          (interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s))) x := by
    rw [tsum_fintype]
    let f := auxiliaryLiftFirstNormalizedContact U s x
    let a := contactActivity U.family t (some s) x
    change (∑ V : AuxiliaryLiftFirstInteractionSupport hS X, a *
      (interfacePerturbedMobiusCoefficient f V.1 : ℝ)) = _
    rw [Finset.sum_coe_sort ((auxiliaryLiftFirstNormalizedBlocks hS X).powerset.erase ∅)
      (fun V => a * (interfacePerturbedMobiusCoefficient f V : ℝ)),
      ← Finset.mul_sum, ← Int.cast_sum, interfacePerturbedMobius_nonempty_eq, Int.cast_sub]
    let R := interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s))
    let H := interfacePerturbedContactFaces U s X.history.interface
    let hit (E : Finset (U.family.Plaquette (some s))) :=
      ∃ p ∈ E, p ∈ U.family.carrier (some s) x
    let A := auxiliaryLiftFirstNormalizedBlockChange U s
    have hnone : f ∅ = (if hit R then 1 else 0) := by
      have hr : R ∆ (∅ : Finset (AuxiliaryLiftFirstNormalizedBlock (U.sectorEquiv s))).biUnion A = R := by
        rw [Finset.biUnion_empty]
        exact symmDiff_bot R
      change (if hit (R ∆ (∅ : Finset _).biUnion A) then 1 else 0) = _
      exact ite_cond_congr (congrArg hit hr)
    have hall : f (auxiliaryLiftFirstNormalizedBlocks hS X) =
        (if hit H then 1 else 0) := by
      change (if hit (R ∆ (auxiliaryLiftFirstNormalizedBlocks hS X).biUnion A) then 1 else 0) = _
      exact ite_cond_congr (congrArg hit (auxiliaryLiftFirstNormalizedBlocks_weightData U s hS X).2.symm)
    rw [hall, hnone, mul_sub]
    have term (E : Finset (U.family.Plaquette (some s))) :
        a * (Int.cast (if hit E then (1 : ℤ) else 0) : ℝ) =
          restrictedContactTerm U.family t (some s) (fun _ => True) E x := by
      unfold restrictedContactTerm contactIndicator
      rw [ite_eq_left trivial, Int.cast_ite, Int.cast_one, Int.cast_zero]
    rw [term H, term R]
  simp_rw [hrow]
  have h (σ : TiltedIsing.Impl.Tetris.Cube → Bool) :
      Summable (restrictedContactTerm U.family t (some s) (fun _ => True)
        (interfacePerturbedContactFaces U s σ)) :=
    (interfaceContactVariation U.family U.normC U.normc U.threshold
      U.normC_pos U.normc_pos U.threshold_pos U.contactNormBound t ht (some s)
      (fun _ => True) (fun _ => True)
      (interfacePerturbedContactFaces U s σ) (interfacePerturbedContactFaces U s σ)).2.2.2.2.2.1
  rw [Summable.tsum_sub (h _) (h _)]
  simp [interfacePerturbedEnergy, interfaceContactFunctional, restrictedContactTerm]

/-- Reference and interaction marks recover the exact contact Boltzmann factor of an actual
auxiliary history. This is the exponential expansion before grouping its marks (Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]). -/
theorem auxiliaryLiftFirstHistory_contactExp_eq_markSum (t : ℝ) (ht : U.threshold ≤ t) :
    let w : AuxiliaryReferenceMark U s ⊕ AuxiliaryLiftFirstInteractionMark U s X hS → ℝ :=
      Sum.elim (auxiliaryReferenceMarkWeight U s t) (auxiliaryLiftFirstInteractionWeight U s t)
    Summable (fun c : (AuxiliaryReferenceMark U s ⊕ AuxiliaryLiftFirstInteractionMark U s X hS) →₀ ℕ =>
      ‖c.prod (fun m l => w m ^ l / (l.factorial : ℝ))‖) ∧
    (∑' c : (AuxiliaryReferenceMark U s ⊕ AuxiliaryLiftFirstInteractionMark U s X hS) →₀ ℕ,
      c.prod (fun m l => w m ^ l / (l.factorial : ℝ))) =
      Real.exp (interfacePerturbedEnergy U s t X.history.interface) := by
  obtain ⟨hRef, hRefSum, _⟩ := auxiliaryReferenceMark_sum U s t ht
  obtain ⟨hInt, hIntSum⟩ := auxiliaryLiftFirstInteractionWeight_sum U s X hS t ht
  let w : AuxiliaryLiftFirstHistoryMark U s X hS → ℝ :=
    Sum.elim (auxiliaryReferenceMarkWeight U s t) (auxiliaryLiftFirstInteractionWeight U s t)
  have hAbs : Summable (fun x => |w x|) := Summable.sum _ hRef hInt
  obtain ⟨hsum, heq⟩ := MarkedGas.tsum_config_eq_exp w hAbs
  refine ⟨hsum, heq.trans ?_⟩
  apply congrArg Real.exp
  have hsplit := Summable.tsum_sum (f := w) hRef.of_abs hInt.of_abs
  change (∑' m, w m) =
    (∑' m, auxiliaryReferenceMarkWeight U s t m) +
      ∑' m, auxiliaryLiftFirstInteractionWeight U s t m at hsplit
  rw [hsplit, hRefSum, hIntSum, add_comm, sub_add_cancel]

/-- The weights of configurations of marks over a fixed auxiliary history are absolutely
summable and sum to the history's positive primitive term. -/
theorem auxiliaryLiftFirstHistoryMarkedConfigWeight_sum (t : ℝ) (ht : U.threshold ≤ t)
    :
    Summable (fun c => ‖auxiliaryLiftFirstHistoryMarkedConfigWeight U s t X hS c‖) ∧
      (∑' c, auxiliaryLiftFirstHistoryMarkedConfigWeight U s t X hS c) =
        Real.exp (-t * X.history.excess + interfacePerturbedEnergy U s t X.history.interface) := by
  obtain ⟨hs, heq⟩ := auxiliaryLiftFirstHistory_contactExp_eq_markSum U s X hS t ht
  unfold auxiliaryLiftFirstHistoryMarkedConfigWeight
  constructor
  · simpa only [norm_mul] using hs.mul_left ‖Real.exp (-t * X.history.excess)‖
  · rw [tsum_mul_left, heq, Real.exp_add]

end
end TiltedIsing.Impl.Interface
