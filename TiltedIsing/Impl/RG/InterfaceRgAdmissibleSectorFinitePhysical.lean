-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorFiniteSum
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPhysicalCompletion
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryPhysicalSector

/-! # The actual physical image mass in auxiliary coefficient coordinates -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Filter TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Transfer
open scoped Classical ENNReal
noncomputable section

/-- At sufficiently large physical temperature parameter β, on every
matching of the selected physical sector, the auxiliary enlarged
coefficient polynomial on that matching's contact carrier equals the
actual image mass. The scales are L = ⌈β^(1/10)⌉ and R = ⌈β^(1/100)⌉
(Proposition 4.15 [`prop:interface-perturbed-positive-completion`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]; §6.5.1 [`sec:interface-rooting`]).

The temperature threshold depends on U and precedes
the size, winding, and selected matching. The contact reference and the
polynomial are evaluated on the same matching cylinder. The summands
are the signed activities of its actual enlarged groups. -/
theorem interfaceImageMass_eq_finiteAuxiliaryPatternSum_eventually {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∀ᶠ β : ℝ in atTop, ∀ {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))
      (M : RootingVolumeTorusTiling n a b),
      let s := U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M.1)
      let Ref := interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s))
      let A : Finset (PatternCollection (U.family.Plaquette (some s))) :=
        Ref.powerset.powerset.subtype
          (fun (F : Finset (Finset (U.family.Plaquette (some s)))) =>
          (F : Set (Finset (U.family.Plaquette (some s)))).Pairwise Disjoint)
      let L := ⌈β ^ (1 / 10 : ℝ)⌉₊
      let R : ℝ := (⌈β ^ (1 / 100 : ℝ)⌉₊ : ℕ)
      ∃ (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s)) (hL : 2 ≤ L) (hR : 2 ≤ R),
        ENNReal.ofReal (∑ F ∈ A, ∏ P : F.val,
          auxiliaryGasActiveContactCoefficient U s hS β L hL R hR β P.val) =
          interfaceImageMass U β hn M := by
  obtain ⟨t₀, hc⟩ := interfaceAuxiliaryPrimitive_eq_finiteEnlargedPatternSum_of_active U
  filter_upwards [eventually_ge_atTop t₀,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).eventually_gt_atTop 1,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).eventually_gt_atTop 1]
    with β ht hL hR
  intro n a b hn M s Ref A L R
  have hS : AuxiliarySectorVerticalActive (U.sectorEquiv s) := by
    dsimp only [s]
    rw [Equiv.apply_symm_apply]
    exact Nat.pos_of_ne_zero (lozengeCount_ne_zero_of_mem M.1 M.2 2)
  have hL' : 2 ≤ L := Nat.lt_ceil.mpr (by exact_mod_cast hL : ((1 : ℕ) : ℝ) < β ^ (1 / 10 : ℝ))
  have hr : 2 ≤ ⌈β ^ (1 / 100 : ℝ)⌉₊ :=
    Nat.lt_ceil.mpr (by exact_mod_cast hR : ((1 : ℕ) : ℝ) < β ^ (1 / 100 : ℝ))
  have hR' : 2 ≤ R := by
    change (2 : ℝ) ≤ ((⌈β ^ (1 / 100 : ℝ)⌉₊ : ℕ) : ℝ)
    exact_mod_cast hr
  refine ⟨hS, hL', hR', ?_⟩
  exact (hc β ht s hS β L hL' R hR').symm.trans
    (interfaceAuxiliaryPrimitive_eq_imageMass U β hn M)

end
end TiltedIsing.Impl.RG
