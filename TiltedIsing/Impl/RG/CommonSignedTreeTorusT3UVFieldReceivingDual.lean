-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldImageReadout
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Dual receiving site coordinates on the actual native grid -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge
open scoped Classical

local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

/-- Inverse Fourier evaluation at a prescribed native receiving coordinate,
as a linear functional on the actual grid generators. -/
@[expose] noncomputable def physicalT3UVAssignedSiteFunctional
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) (z : Fin 4 × Q[T]) :
    GeneratorSpace G.modes →ₗ[ℂ] ℂ :=
  ∑ j : Fin (2*G.modes), if physicalT3AssignedSlotLabel G j = z.1 then
    physicalT3AssignedSlotSiteCoefficient G j z.2 • LinearMap.proj j else 0

/-- The linear functional evaluates to the original signed inverse Fourier
coefficient. -/
theorem physicalT3_uvAssignedSiteFunctional_apply
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (z : Fin 4 × Q[T]) (v : GeneratorSpace G.modes) :
    physicalT3UVAssignedSiteFunctional G z v = physicalT3AssignedSiteReadout G v z.1 z.2 := by
  unfold physicalT3UVAssignedSiteFunctional physicalT3AssignedSiteReadout
  simp only [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp only [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
    mul_comm, LinearMap.zero_apply]

/-- Site reconstruction is inverse to the signed ordered Fourier
coefficient, so the latter extracts the unit coefficient at precisely
its own coloured and flavoured receiving site. -/
theorem physicalT3_uvAssignedSiteFunctional_site
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) (D : AdaptedInfraredCutoffData)
    (z w : Fin 4 × Q[T]) :
    physicalT3UVAssignedSiteFunctional G z
      (physicalT3SiteGenerator G D ((w.1, JetMultiIndex.zero), w.2)) =
      if z = w then 1 else 0 := by
  let A := Fin 4 × Q[T]
  let site (a : A) := physicalT3SiteGenerator G D ((a.1, JetMultiIndex.zero), a.2)
  let R : GeneratorSpace G.modes →ₗ[ℂ] (A → ℂ) :=
    LinearMap.pi (physicalT3UVAssignedSiteFunctional G)
  let L : (A → ℂ) →ₗ[ℂ] GeneratorSpace G.modes := (Pi.basisFun ℂ A).constr ℂ site
  have hL (f : A → ℂ) : L f = ∑ a, f a • site a := by
    dsimp only [L]
    rw [Module.Basis.constr_apply_fintype]
    rfl
  have hv (v : GeneratorSpace G.modes) : L (R v) = v := by
    rw [hL, Fintype.sum_prod_type]
    simp only [R, LinearMap.pi_apply, physicalT3_uvAssignedSiteFunctional_apply, site]
    exact physicalT3_uvAssignedSiteReadout_reconstruct G D v
  have hdim : Module.finrank ℂ (A → ℂ) = Module.finrank ℂ (GeneratorSpace G.modes) := by
    have hn := Fintype.card_congr G.grid
    change Fintype.card (Fin G.modes) = Fintype.card (Fin 2 × AddChar Q[T] ℂ) at hn
    simp only [Fintype.card_fin, Fintype.card_prod, AddChar.card_eq] at hn
    simp only [A, GeneratorSpace, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin]
    omega
  have hI : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr (fun a => ⟨R a, hv a⟩)
  have hsite : L (Pi.single w 1) = site w := by
    simp [hL]
  have hread : R (site w) = Pi.single w 1 := hI ((hv (site w)).trans hsite.symm)
  simpa only [R, LinearMap.pi_apply, site, Pi.single_apply] using congrFun hread z

end TiltedIsing.Impl.RG.Packet3
