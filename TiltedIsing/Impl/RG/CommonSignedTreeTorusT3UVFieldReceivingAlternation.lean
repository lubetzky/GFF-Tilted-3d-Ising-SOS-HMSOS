-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldImageOrder
import Mathlib.GroupTheory.Perm.Fin

/-! # Alternating the original signed UV receiving fibres -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- Alternate at the receiving word after summing the native image
histories. The averaging factor belongs to the exterior degree and
preserves the polynomial of the original ordered coefficients. -/
@[expose] noncomputable def physicalT3UVFieldAlternatingImageFibre
    {A : Type*} {d : ℕ} (c : (Fin d → A) → ℂ) (z : Fin d → A) : ℂ :=
  ((d.factorial : ℂ)⁻¹) * ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℂ) * c (z ∘ σ)

private theorem uvFieldAlternation_word_sum
    {A M : Type*} [Fintype A] [AddCommGroup M] [Module ℂ M]
    {d : ℕ} (W : M [⋀^Fin d]→ₗ[ℂ] ExteriorAlgebra ℂ M)
    (v : A → M) (c : (Fin d → A) → ℂ) :
    (∑ z, physicalT3UVFieldAlternatingImageFibre c z • W (v ∘ z)) =
      ∑ z, c z • W (v ∘ z) := by
  have hperm (σ : Equiv.Perm (Fin d)) (z : Fin d → A) :
      W (v ∘ (z ∘ σ)) = (Equiv.Perm.sign σ : ℂ) • W (v ∘ z) := by
    rw [← Function.comp_assoc, W.map_perm, Units.smul_def, Int.cast_smul_eq_zsmul]
  have hsum (σ : Equiv.Perm (Fin d)) :
      (∑ z, ((Equiv.Perm.sign σ : ℂ) * c (z ∘ σ)) • W (v ∘ z)) =
        ∑ z, c z • W (v ∘ z) := by
    let e : (Fin d → A) ≃ (Fin d → A) :=
      Equiv.arrowCongr σ.symm (Equiv.refl A)
    calc
      _ = ∑ z, c (e z) • W (v ∘ e z) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [mul_comm, mul_smul, ← hperm σ z]
        rfl
      _ = _ := e.sum_comp (fun y => c y • W (v ∘ y))
  simp only [physicalT3UVFieldAlternatingImageFibre, mul_smul, Finset.sum_smul,
    ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_smul]
  have hd : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hd, one_smul]

/-- The signed receiving permutation average can be inserted in the
native field order without changing its exterior readout. -/
theorem physicalT3_uvNativeFieldOrder_eq_alternatingImageFibres
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (k : ℕ)
    (o : X[T] → HexCoord) (ho : ∀ q, (o q : X[T]) = q) :
    let X : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge) := 0
    let D := physicalNativeShellChart (movingNativeChart O)
    physicalTorusUVSiteFieldLogOrder F β ξ hT G S O cut r G.sites X 0 (k+1) -
        physicalTorusUVSiteLogOrder F β ξ hT G S O cut r G.sites X 0 (k+1) • 1 =
      ∑ n ∈ Finset.range (2 * G.modes), ∑ z : Fin (n+2) → Fin 4 × Q[T],
        physicalT3UVFieldAlternatingImageFibre
          (fun z => physicalT3UVFieldImageFibre F β ξ hT G S O cut r k o (n+2)
            (fun i => (z i).1) (fun i => (z i).2)) z •
          ExteriorAlgebra.ιMulti ℂ (n+2) (fun i =>
            physicalT3SiteGenerator G D (((z i).1, JetMultiIndex.zero), (z i).2)) := by
  intro X D
  rw [physicalT3_uvNativeFieldOrder_eq_signedImageFibres F β ξ hT G S O cut r k o ho]
  refine Finset.sum_congr rfl fun n _ => ?_
  let v (z : Fin 4 × Q[T]) := physicalT3SiteGenerator G D ((z.1, JetMultiIndex.zero), z.2)
  let c (z : Fin (n+2) → Fin 4 × Q[T]) :=
    physicalT3UVFieldImageFibre F β ξ hT G S O cut r k o (n+2)
      (fun i => (z i).1) (fun i => (z i).2)
  let W := ExteriorAlgebra.ιMulti ℂ (n+2) (M := GeneratorSpace G.modes)
  have h := uvFieldAlternation_word_sum W v c
  rw [← (Equiv.arrowProdEquivProdArrow (Fin (n+2)) (fun _ => Fin 4)
    (fun _ => Q[T])).symm.sum_comp (fun z => c z • W (v ∘ z)), Fintype.sum_prod_type] at h
  exact h.symm

end TiltedIsing.Impl.RG.Packet3
