-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryRestrictedFaces
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryReference
public import TiltedIsing.Impl.Interface.InterfacePerturbedAbsoluteHistoryMobius
import TiltedIsing.Impl.Interface.InterfaceMarkedGasSignedExp
import TiltedIsing.Impl.Interface.ContactVariation
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # The signed mark expansion of one active auxiliary history -/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)
  (X : AuxiliaryInterfaceHistory (U.sectorEquiv s))

/-- Contact faces of the patch reconstructed from the indicated expanded blocks. -/
def auxiliaryBlockContactFaces (J : Finset (Finset (AuxiliaryHistoryBaseComponent X))) :
    Finset (U.family.Plaquette (some s)) :=
  interfacePerturbedContactFaces U s
    (cylInterfaceRestrictedInterface X.history (fun B => ∃ K ∈ J, B ∈ K))

/-- Nonempty subsets of the expanded blocks of the actual history. -/
abbrev AuxiliaryInteractionSupport {S : InterfaceMatchingSector} (Y : AuxiliaryInterfaceHistory S) :=
  ↥((auxiliaryHistoryExpandedComponents Y).powerset.erase ∅)

/-- A label and the nonempty subfamily of expanded blocks in its interaction mark. -/
abbrev AuxiliaryInteractionMark :=
  AuxiliaryInteractionSupport X × U.family.Label (some s)

/-- The Boolean contact predicate as an integer, for finite Möbius inversion (Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]). -/
def auxiliaryBlockContact (x : U.family.Label (some s))
    (J : Finset (Finset (AuxiliaryHistoryBaseComponent X))) : ℤ :=
  if ∃ p ∈ auxiliaryBlockContactFaces U s X J, p ∈ U.family.carrier (some s) x then 1 else 0

/-- The activity of an interaction mark times its inclusion-exclusion coefficient. -/
def auxiliaryInteractionWeight (t : ℝ) (m : AuxiliaryInteractionMark U s X) : ℝ :=
  contactActivity U.family t (some s) m.2 *
    (interfacePerturbedMobiusCoefficient (auxiliaryBlockContact U s X m.2) m.1.1 : ℝ)

private theorem auxiliaryBlockContact_none :
    auxiliaryBlockContactFaces U s X ∅ =
      interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s)) := by
  have h : (fun B : AuxiliaryHistoryBaseComponent X =>
      ∃ K ∈ (∅ : Finset (Finset (AuxiliaryHistoryBaseComponent X))), B ∈ K) =
      (fun _ => False) := by funext B; simp
  unfold auxiliaryBlockContactFaces
  rw [h, auxiliaryRestrictedInterface_none]

private theorem auxiliaryBlockContact_all :
    auxiliaryBlockContactFaces U s X (auxiliaryHistoryExpandedComponents X) =
      interfacePerturbedContactFaces U s X.history.interface := by
  have h : (fun B : AuxiliaryHistoryBaseComponent X =>
      ∃ K ∈ auxiliaryHistoryExpandedComponents X, B ∈ K) = (fun _ => True) := by
    funext B
    have hp := (auxiliaryHistoryExpandedComponents_isOverlapPartition X).1
    have hb : B ∈ (auxiliaryHistoryExpandedComponents X).biUnion id := by rw [hp]; exact Finset.mem_univ _
    exact propext ⟨fun _ => trivial, fun _ => Finset.mem_biUnion.mp hb⟩
  unfold auxiliaryBlockContactFaces
  rw [h, auxiliaryRestrictedInterface_all]

private theorem auxiliaryInteractionWeight_summable_fiber (t : ℝ) (ht : U.threshold ≤ t)
    (V : AuxiliaryInteractionSupport X) :
    Summable (fun x : U.family.Label (some s) => auxiliaryInteractionWeight U s X t (V, x)) := by
  unfold auxiliaryInteractionWeight interfacePerturbedMobiusCoefficient
  simp only [Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  apply summable_sum
  intro J _
  have h := (interfaceContactVariation U.family U.normC U.normc U.threshold
    U.normC_pos U.normc_pos U.threshold_pos U.contactNormBound t ht (some s)
    (fun _ => True) (fun _ => True) (auxiliaryBlockContactFaces U s X J)
    (auxiliaryBlockContactFaces U s X J)).2.2.2.2.2.1
  apply (h.mul_left ((((-1 : ℤ) ^ (V.1.card - J.card) : ℤ) : ℝ))).congr
  intro x
  rw [restrictedContactTerm, ite_eq_left trivial, auxiliaryBlockContact, contactIndicator]
  split_ifs <;> push_cast <;> ring

/-- The total activity of the interaction marks over one actual history converges absolutely
and equals its contact-energy increment from the reference. -/
theorem auxiliaryInteractionWeight_sum (t : ℝ) (ht : U.threshold ≤ t) :
    Summable (fun m : AuxiliaryInteractionMark U s X => |auxiliaryInteractionWeight U s X t m|) ∧
      (∑' m : AuxiliaryInteractionMark U s X, auxiliaryInteractionWeight U s X t m) =
        interfacePerturbedEnergy U s t X.history.interface -
          interfacePerturbedEnergy U s t (auxiliaryReference (U.sectorEquiv s)) := by
  let W := auxiliaryInteractionWeight U s X t
  have hs : Summable (fun m : AuxiliaryInteractionMark U s X => |W m|) :=
    (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
      ⟨fun V => (auxiliaryInteractionWeight_summable_fiber U s X t ht V).abs,
        Summable.of_finite⟩
  refine ⟨hs, ?_⟩
  let swap := Equiv.prodComm (U.family.Label (some s)) (AuxiliaryInteractionSupport X)
  have hswap : Summable (fun p : U.family.Label (some s) × AuxiliaryInteractionSupport X =>
      W (p.2, p.1)) := (swap.summable_iff).mpr hs.of_abs
  have hreindex : (∑' m, W m) =
      ∑' x : U.family.Label (some s), ∑' V : AuxiliaryInteractionSupport X, W (V, x) :=
    (swap.tsum_eq W).symm.trans (hswap.tsum_prod' (fun _ => Summable.of_finite))
  change (∑' m, W m) = _
  rw [hreindex]
  have hrow (x : U.family.Label (some s)) :
      (∑' V : AuxiliaryInteractionSupport X, W (V, x)) =
        restrictedContactTerm U.family t (some s) (fun _ => True)
          (interfacePerturbedContactFaces U s X.history.interface) x -
        restrictedContactTerm U.family t (some s) (fun _ => True)
          (interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s))) x := by
    rw [tsum_fintype]
    let f := auxiliaryBlockContact U s X x
    let a := contactActivity U.family t (some s) x
    change (∑ V : AuxiliaryInteractionSupport X, a *
      (interfacePerturbedMobiusCoefficient f V.1 : ℝ)) = _
    rw [Finset.sum_coe_sort ((auxiliaryHistoryExpandedComponents X).powerset.erase ∅)
      (fun V => a * (interfacePerturbedMobiusCoefficient f V : ℝ)),
      ← Finset.mul_sum, ← Int.cast_sum, interfacePerturbedMobius_nonempty_eq, Int.cast_sub]
    unfold f auxiliaryBlockContact
    rw [auxiliaryBlockContact_all, auxiliaryBlockContact_none]
    simp [restrictedContactTerm, contactIndicator, a, mul_sub]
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
theorem auxiliaryHistory_contactExp_eq_markSum (t : ℝ) (ht : U.threshold ≤ t) :
    let w : AuxiliaryReferenceMark U s ⊕ AuxiliaryInteractionMark U s X → ℝ :=
      Sum.elim (auxiliaryReferenceMarkWeight U s t) (auxiliaryInteractionWeight U s X t)
    Summable (fun c : (AuxiliaryReferenceMark U s ⊕ AuxiliaryInteractionMark U s X) →₀ ℕ =>
      ‖c.prod (fun m l => w m ^ l / (l.factorial : ℝ))‖) ∧
    (∑' c : (AuxiliaryReferenceMark U s ⊕ AuxiliaryInteractionMark U s X) →₀ ℕ,
      c.prod (fun m l => w m ^ l / (l.factorial : ℝ))) =
      Real.exp (interfacePerturbedEnergy U s t X.history.interface) := by
  obtain ⟨hRef, hRefSum, _⟩ := auxiliaryReferenceMark_sum U s t ht
  obtain ⟨hInt, hIntSum⟩ := auxiliaryInteractionWeight_sum U s X t ht
  let w := Sum.elim (auxiliaryReferenceMarkWeight U s t) (auxiliaryInteractionWeight U s X t)
  have hAbs : Summable (fun x => |w x|) := Summable.sum _ hRef hInt
  obtain ⟨hsum, heq⟩ := MarkedGas.tsum_config_eq_exp w hAbs
  refine ⟨hsum, heq.trans ?_⟩
  apply congrArg Real.exp
  have hsplit := Summable.tsum_sum (f := w) hRef.of_abs hInt.of_abs
  change (∑' m, w m) =
    (∑' m, auxiliaryReferenceMarkWeight U s t m) +
      ∑' m, auxiliaryInteractionWeight U s X t m at hsplit
  rw [hsplit, hRefSum, hIntSum, add_comm, sub_add_cancel]

end
end TiltedIsing.Impl.Interface
