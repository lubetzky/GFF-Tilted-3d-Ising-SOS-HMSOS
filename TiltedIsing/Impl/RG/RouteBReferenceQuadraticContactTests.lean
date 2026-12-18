-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceQuadraticReceiverMatch
import all TiltedIsing.Impl.Reference.PositionPlaneCarryContact
import TiltedIsing.Impl.Reference.PlaneDerivativeFactor

/-! # Recovering bare and slope contacts from conserved quadratic tests -/

public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

local notation "QuadLabel" => (Fin 2 → Bool × Bool) × Option (Fin 2 × Fin 2)
local notation "pair" => nativePositionLocalPairColors

private theorem quadraticTestSum_eq (D : AdaptedInfraredCutoffData) (χ : Bool)
    (p : Slots 2 0 → Plane) (c : QuadLabel → ℂ)
    (hRev : ∀ s, c (pair χ ∘ Equiv.swap 0 1,s) = 0)
    (hFirst : ∀ a, c (pair χ,some (0,a)) = 0) :
    (∑ l, c l * packet9RouteB_quadraticContactTest D (pair χ) p l) =
      c (pair χ,none) +
        ∑ a : Fin 2, c (pair χ,some (1,a)) * planeLinePairing (packet7C3Parameters D)
          (packet7C3PositionScale_pos D) (p (.inl 1)) (planeUnit a) := by
  classical
  unfold packet9RouteB_quadraticContactTest
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Fintype.sum_eq_single (1 : Equiv.Perm (Fin 2))]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single (pair χ)]
    · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, Equiv.Perm.coe_one,
        Function.comp_id, id_eq, ite_true, one_mul]
      rw [Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp [hFirst, nativePositionQuadraticContactDirs, Fin.prod_univ_two, planeDerivFactor]
    · intro β _ hβ
      simp [hβ]
    · simp
  · intro π hπ
    obtain rfl | rfl := finTwo_perm_eq π
    · exact (hπ rfl).elim
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single (pair χ ∘ Equiv.swap 0 1)]
      · simp [hRev]
      · intro β _ hβ
        simp [hβ]
      · simp

private noncomputable def slopeTest (D : AdaptedInfraredCutoffData)
    (a : Fin 2) : Slots 2 0 → Plane :=
  let p := (planeSpectrumEquiv (packet7C3Parameters D)).symm
    ((packet7InitialRadius D / 2) • planeUnit a)
  Sum.elim ![-p,p] Fin.elim0

private theorem slopeTest_conserved (D : AdaptedInfraredCutoffData) (a : Fin 2) :
    ∑ k, slopeTest D a k = 0 := by
  simp [slopeTest, Fintype.sum_sum_type, Fin.sum_univ_two]

private theorem slopeTest_read (D : AdaptedInfraredCutoffData) (a b : Fin 2) :
    planeLinePairing (packet7C3Parameters D) (packet7C3PositionScale_pos D)
      (slopeTest D a (.inl 1)) (planeUnit b) = if a = b then Complex.I else 0 := by
  let s := packet7InitialRadius D / 2
  have hs : s ≠ 0 := (packet7C3PositionScale_pos D).ne'
  rw [planeLinePairing_eq]
  change Complex.I * ((momentumPairing ((planeSpectrumEquiv (packet7C3Parameters D))
    ((planeSpectrumEquiv (packet7C3Parameters D)).symm (s • planeUnit a))) (s⁻¹ • planeUnit b) : ℝ) : ℂ) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  fin_cases a <;> fin_cases b <;> simp [planeUnit, momentumPairing, Prod.smul_mk, smul_eq_mul, hs]

private theorem quadraticContact_hasSum_of_test
    {I : Type*} (D : AdaptedInfraredCutoffData) (χ : Bool)
    (c : I → QuadLabel → ℂ) (read : (Slots 2 0 → Plane) → ℂ)
    (hRev : ∀ i s, c i (pair χ ∘ Equiv.swap 0 1,s) = 0)
    (hFirst : ∀ i a, c i (pair χ,some (0,a)) = 0)
    (h : ∀ p : Slots 2 0 → Plane, (∑ k, p k) = 0 →
      HasSum (fun i => ∑ l, c i l * packet9RouteB_quadraticContactTest D (pair χ) p l) (read p)) :
    ∀ a : Option (Fin 2), HasSum (fun i => c i (pair χ,a.map fun b => (1,b)))
      (a.elim (read 0) (fun b => (read (slopeTest D b) - read 0) * Complex.I⁻¹)) := by
  have hPoly (p : Slots 2 0 → Plane) (hp : (∑ k, p k) = 0) :
      HasSum (fun i => c i (pair χ,none) +
        ∑ a : Fin 2, c i (pair χ,some (1,a)) * planeLinePairing (packet7C3Parameters D)
          (packet7C3PositionScale_pos D) (p (.inl 1)) (planeUnit a)) (read p) :=
    (h p hp).congr_fun fun i => (quadraticTestSum_eq D χ p (c i) (hRev i) (hFirst i)).symm
  have hBare := hPoly 0 (by simp)
  have hZero (b : Fin 2) : planeLinePairing (packet7C3Parameters D) (packet7C3PositionScale_pos D)
      ((0 : Slots 2 0 → Plane) (.inl 1)) (planeUnit b) = 0 := by
    simp
  simp only [hZero, mul_zero, Finset.sum_const_zero, add_zero] at hBare
  intro a
  cases a with
  | none => exact hBare
  | some a =>
    have hS := hPoly (slopeTest D a) (slopeTest_conserved D a)
    have hSingle (f : Fin 2 → ℂ) :
        (∑ b : Fin 2, f b * (if a = b then Complex.I else 0)) = f a * Complex.I := by
      classical
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    simp_rw [slopeTest_read, hSingle] at hS
    have hc : HasSum (fun i => c i (pair χ,some (1,a)) * Complex.I)
        (read (slopeTest D a) - read 0) :=
      (hS.sub hBare).congr_fun (fun i => by simp)
    change HasSum (fun i => c i (pair χ,some (1,a)))
      ((read (slopeTest D a) - read 0) * Complex.I⁻¹)
    have hOut := hc.mul_right (Complex.I)⁻¹
    simpa only [mul_assoc, mul_inv_cancel₀ Complex.I_ne_zero, mul_one] using hOut

/-- Equal conserved tests of two signed quadratic contact series imply
common scalar sums for the canonical bare and slope coefficients. -/
theorem packet9RouteB_quadraticContacts_have_common_sums_of_tests
    {I J : Type*} (D : AdaptedInfraredCutoffData) (χ : Bool)
    (c : I → QuadLabel → ℂ) (e : J → QuadLabel → ℂ)
    (read : (Slots 2 0 → Plane) → ℂ)
    (hRev : ∀ i s, c i (pair χ ∘ Equiv.swap 0 1,s) = 0)
    (hFirst : ∀ i a, c i (pair χ,some (0,a)) = 0)
    (hRev' : ∀ j s, e j (pair χ ∘ Equiv.swap 0 1,s) = 0)
    (hFirst' : ∀ j a, e j (pair χ,some (0,a)) = 0)
    (h : ∀ p : Slots 2 0 → Plane, (∑ k, p k) = 0 →
      HasSum (fun i => ∑ l, c i l * packet9RouteB_quadraticContactTest D (pair χ) p l) (read p))
    (h' : ∀ p : Slots 2 0 → Plane, (∑ k, p k) = 0 →
      HasSum (fun j => ∑ l, e j l * packet9RouteB_quadraticContactTest D (pair χ) p l) (read p)) :
    ∀ a : Option (Fin 2), ∃ z,
      HasSum (fun i => c i (pair χ,a.map fun b => (1,b))) z ∧
      HasSum (fun j => e j (pair χ,a.map fun b => (1,b))) z := by
  intro a
  exact ⟨_, quadraticContact_hasSum_of_test D χ c read hRev hFirst h a,
    quadraticContact_hasSum_of_test D χ e read hRev' hFirst' h' a⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
