-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4MarkedRetainedSymbols
public import TiltedIsing.Impl.Reference.W4FirstShellSupportHalf
import Mathlib.Tactic

/-! # The contact term of the marked conserved sums at the retained coordinates

At a retained coordinate with conserved flavour neutral signed momentum and two slots, the slots
form a diagonal pair `{phi^-_x, phi^+_x}` (equal mode and chirality, opposite colours).  At every
other degree the retained coordinate is not a diagonal pair.  The coordinate of the unit contact
`nativeSourceUnit` at a diagonal pair of chirality `w'` is `-(L^2)^-1` times the divisor of the
contact when `w' = w`, and zero otherwise.  These facts identify a constant `T` that vanishes at
every degree but two and equals the symbol at zero quasi-momentum at degree two with the contact
term of the conserved sums, given the zero-mode bilinear of the kernel. -/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters
  TiltedIsing.Impl.Grassmann TwoBlock TiltedIsing.Impl.RG.Weak51

private theorem twoPointKernel_smul_W102 {c L : ℝ} (a : ℂ) (V : Alg (irDim c L)) (n : ℤ × ℤ)
    (w : ℤˣ) : twoPointKernel c L (a • V) n w = a * twoPointKernel c L V n w := by
  unfold twoPointKernel pairCoeff
  split
  · simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
    ring
  · rw [mul_zero]

/-- **The unit contact at a diagonal pair.**  The coordinate of `nativeSourceUnit` of chirality `w`
at the diagonal pair `{phi^-_x, phi^+_x}` is `-(L^2)^-1` times the divisor of depth `j` when the
chirality of the generator pair `x` is `w`, and zero otherwise. -/
theorem coord_nativeSourceUnit_pair (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {L : ℝ}
    (hL : 0 < L) (j : ℕ) (x : Fin (irDim (packet7InitialRadius D) L)) :
    (basis (irDim (packet7InitialRadius D) L)).coord {phiIdx x false, phiIdx x true}
        (nativeSourceUnit D g w L j) =
      -(((L : ℂ) ^ 2)⁻¹ * (nativeDivisor D g j *
        if ((irEquiv (packet7InitialRadius D) L).symm x).2 = w then 1 else 0)) := by
  classical
  rcases hy : (irEquiv (packet7InitialRadius D) L).symm x with ⟨⟨n, hn⟩, w'⟩
  have hx : x = irEquiv (packet7InitialRadius D) L (⟨n, hn⟩, w') := by
    rw [← hy, Equiv.apply_symm_apply]
  have hk := twoPointKernel_localQuadratic (packet7InitialRadius D) hL
    (fun v : ℤˣ => if v = w then (1 : ℂ) else 0) (fun _ => ((0 : ℂ), (0 : ℂ))) hn w'
  have hk2 : twoPointKernel (packet7InitialRadius D) L (nativeSourceUnit D g w L j) n w' =
      nativeDivisor D g j * (if w' = w then 1 else 0) := by
    unfold nativeSourceUnit
    rw [twoPointKernel_smul_W102, hk]
    simp
  have hk3 : twoPointKernel (packet7InitialRadius D) L (nativeSourceUnit D g w L j) n w' =
      (L : ℂ) ^ 2 * -((basis (irDim (packet7InitialRadius D) L)).repr
        (nativeSourceUnit D g w L j) {phiIdx x false, phiIdx x true}) := by
    unfold twoPointKernel pairCoeff
    rw [dif_pos hn, ← hx]
  have hL1 : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  rw [Module.Basis.coord_apply]
  rw [hk2] at hk3
  show _ = -(((L : ℂ) ^ 2)⁻¹ * (nativeDivisor D g j * if w' = w then 1 else 0))
  rw [hk3]
  field_simp

/-- **Two flavour neutral conserved slots form a diagonal pair.**  Two retained slots of zero signed
torus momentum and zero flavour charge have equal generator pairs and opposite colours. -/
theorem retained_pair_of_neutral (G : AdaptedInfraredCutoffData) (L : ℝ)
    (hL : 0 < packet7InitialRadius G / 2 * L)
    (i : Fin 2 → Fin (irDim (packet7InitialRadius G) L)) (p : Fin 2 → Bool)
    (hS : (∑ k, packet7C3RetainedPhaseSign (!(p k)) •
      referenceDensityShellMomentum (packet7InitialRadius G / 2 * L)
        ((irEquiv (packet7InitialRadius G) L).symm (i k)).1.val) = 0)
    (hn' : (∑ k, referenceFlavorCharge (packet7C3SeedJetLabel G
      ((irEquiv (packet7InitialRadius G) L).symm (i k)).2 (p k))) = 0) :
    i 0 = i 1 ∧ p 0 ≠ p 1 := by
  classical
  obtain ⟨hfl, hbl⟩ := jetKernelOneStep_quadratic_flavor_charge infraredLabelFlavor
    (fun b : Fin 4 => b.val % 2 == 0)
    (fun k => packet7C3SeedJetLabel G ((irEquiv (packet7InitialRadius G) L).symm (i k)).2 (p k))
    hn'
  have hbl' : p 0 ≠ p 1 := by
    have h : packet7C3NativeModeColour (packet7C3SeedJetLabel G
        ((irEquiv (packet7InitialRadius G) L).symm (i 0)).2 (p 0)) ≠
        packet7C3NativeModeColour (packet7C3SeedJetLabel G
        ((irEquiv (packet7InitialRadius G) L).symm (i 1)).2 (p 1)) := hbl
    rwa [seedJetLabel_colour, seedJetLabel_colour] at h
  have hw : ((irEquiv (packet7InitialRadius G) L).symm (i 0)).2 =
      ((irEquiv (packet7InitialRadius G) L).symm (i 1)).2 := by
    have h : packet7C3NativeModeChirality G (packet7C3SeedJetLabel G
        ((irEquiv (packet7InitialRadius G) L).symm (i 0)).2 (p 0)) =
        packet7C3NativeModeChirality G (packet7C3SeedJetLabel G
        ((irEquiv (packet7InitialRadius G) L).symm (i 1)).2 (p 1)) := by
      unfold packet7C3NativeModeChirality
      rw [hfl]
    rwa [seedJetLabel_chirality, seedJetLabel_chirality] at h
  have hL' : packet7InitialRadius G / 2 * L ≠ 0 := hL.ne'
  have hmom : referenceDensityShellMomentum (packet7InitialRadius G / 2 * L)
      ((irEquiv (packet7InitialRadius G) L).symm (i 0)).1.val =
      referenceDensityShellMomentum (packet7InitialRadius G / 2 * L)
      ((irEquiv (packet7InitialRadius G) L).symm (i 1)).1.val := by
    rw [Fin.sum_univ_two] at hS
    revert hS hbl'
    cases p 0 <;> cases p 1 <;> intro hS hbl'
    · exact absurd rfl hbl'
    · simp only [packet7C3RetainedPhaseSign, Bool.not_false, Bool.not_true, ite_true,
        Bool.false_eq_true, ite_false, one_smul, neg_smul] at hS
      exact (neg_add_eq_zero.mp (by rw [add_comm]; exact hS)).symm
    · simp only [packet7C3RetainedPhaseSign, Bool.not_false, Bool.not_true, ite_true,
        Bool.false_eq_true, ite_false, one_smul, neg_smul] at hS
      exact neg_add_eq_zero.mp hS
    · exact absurd rfl hbl'
  have hcoord : ∀ k : ℤ × ℤ, referenceDensityModeCoordinate k =
      ((packet7InitialRadius G / 2 * L) / (2 * Real.pi)) •
        referenceDensityShellMomentum (packet7InitialRadius G / 2 * L) k := fun k =>
    referenceDensityModeCoordinate_eq_of_physicalMomentum _ hL' k
  have hcc := (hcoord ((irEquiv (packet7InitialRadius G) L).symm (i 0)).1.val).trans
    ((congrArg _ hmom).trans (hcoord ((irEquiv (packet7InitialRadius G) L).symm (i 1)).1.val).symm)
  have h1 := congrArg Prod.fst hcc
  have h2 := congrArg Prod.snd hcc
  simp only [referenceDensityModeCoordinate, add_left_inj, Int.cast_inj] at h1 h2
  have hm : (irEquiv (packet7InitialRadius G) L).symm (i 0) =
      (irEquiv (packet7InitialRadius G) L).symm (i 1) :=
    Prod.ext (Subtype.ext (Prod.ext h1 h2)) hw
  exact ⟨(irEquiv (packet7InitialRadius G) L).symm.injective hm, hbl'⟩

/-- **The contact identification.**  Let `T` be a constant that vanishes at every degree other than
two and equals the symbol of `K` at zero quasi-momentum at degree two on flavour neutral words,
and let the symbol of `K` at the diagonal pair of chirality `w` and zero quasi-momentum be
`b₁` times the divisor of depth one for `w = 1` and zero otherwise.  Then `T` equals the colour
signed contact term of the marked conserved sums, with the unit contact of chirality `1` and depth
`1`, at every retained coordinate of conserved flavour neutral signed momentum. -/
theorem markedContact_identification (G : AdaptedInfraredCutoffData) (g : ℂ)
    (K : JetKernel G.shell.p) (b₁ : ℂ) (T : ∀ n : ℕ, (Fin (n + 2) → Fin 4) → ℂ)
    (hT0 : ∀ (n : ℕ) (β : Fin (n + 2) → Fin 4), n ≠ 0 → T n β = 0)
    (hTz : ∀ β : Fin 2 → Fin 4, (∑ k, referenceFlavorCharge (β k)) = 0 →
      T 0 β = K.symbol 1 β (fun _ => 0))
    (hR2 : ∀ w : ℤˣ, K.symbol 1 (fun k : Fin 2 => packet7C3SeedJetLabel G w (decide (k = 1)))
      (fun _ => 0) = if w = 1 then b₁ * nativeDivisor G g 1 else 0) :
    ∀ᶠ L : ℝ in atTop, ∀ _hT : 0 < packet7InitialRadius G / 2 * L,
      ∀ (n : ℕ) (u : Finset (Fin (4 * irDim (packet7InitialRadius G) L))) (hn : u.card = n + 2)
        (i : Fin (n + 2) → Fin (irDim (packet7InitialRadius G) L)) (p : Fin (n + 2) → Bool),
        (∀ k, u.orderEmbOfFin hn k = phiIdx (i k) (p k)) →
        (∀ Z, (basis _).coord u (nativeReceivingLowModeProjection (packet7InitialRadius G) L 1 Z) =
          (basis _).coord u Z) →
        (∑ k, packet7C3RetainedPhaseSign (!(p k)) •
          referenceDensityShellMomentum (packet7InitialRadius G / 2 * L)
            ((irEquiv (packet7InitialRadius G) L).symm (i k)).1.val) = 0 →
        (∑ k, referenceFlavorCharge (packet7C3SeedJetLabel G
          ((irEquiv (packet7InitialRadius G) L).symm (i k)).2 (p k))) = 0 →
        T n (fun k => packet7C3SeedJetLabel G ((irEquiv (packet7InitialRadius G) L).symm (i k)).2
            (p k)) =
          (∏ k, if p k then (1 : ℂ) else -1) * ((L : ℂ) ^ 2) ^ (n + 1) * b₁ *
            (basis _).coord u (nativeSourceUnit G g 1 L 1) := by
  classical
  refine Filter.Eventually.of_forall fun L hT n u hn i p hu hMask hS hn' => ?_
  have hL : 0 < L := (mul_pos_iff_of_pos_left (planeHalf_pos G)).mp hT
  by_cases hn0 : n = 0
  · subst hn0
    obtain ⟨hi, hp⟩ := retained_pair_of_neutral G L hT i p hS hn'
    have hlt : phiIdx (i 0) (p 0) < phiIdx (i 1) (p 1) := by
      rw [← hu 0, ← hu 1]
      exact (u.orderEmbOfFin hn).strictMono (by decide)
    have hp01 : p 0 = false ∧ p 1 = true := by
      rw [← hi] at hlt
      cases h0 : p 0 <;> cases h1 : p 1 <;> rw [h0, h1] at hlt <;> rw [h0, h1] at hp
      · exact absurd rfl hp
      · exact ⟨rfl, rfl⟩
      · exact absurd hlt (not_lt.mpr (phiIdx_false_lt_true _).le)
      · exact absurd rfl hp
    have hu' : u = {phiIdx (i 0) false, phiIdx (i 0) true} := by
      have hm0 : phiIdx (i 0) (p 0) ∈ u := by
        rw [← hu 0]; exact Finset.orderEmbOfFin_mem _ _ _
      have hm1 : phiIdx (i 1) (p 1) ∈ u := by
        rw [← hu 1]; exact Finset.orderEmbOfFin_mem _ _ _
      rw [hp01.1] at hm0
      rw [hp01.2, ← hi] at hm1
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      · rw [hn, Finset.card_pair (phiIdx_false_lt_true (i 0)).ne]
    have hα : (fun k : Fin 2 => packet7C3SeedJetLabel G
        ((irEquiv (packet7InitialRadius G) L).symm (i k)).2 (p k)) =
        fun k : Fin 2 => packet7C3SeedJetLabel G
          ((irEquiv (packet7InitialRadius G) L).symm (i 0)).2 (decide (k = 1)) := by
      funext k
      fin_cases k
      · simp [hp01.1]
      · simp [hp01.2, ← hi]
    have hprod : (∏ k : Fin 2, if p k then (1 : ℂ) else -1) = -1 := by
      rw [Fin.prod_univ_two, hp01.1, hp01.2]; simp
    have hL1 : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    rw [hTz _ hn', hα, hR2, hu', coord_nativeSourceUnit_pair G g 1 hL 1 (i 0), hprod]
    by_cases hw1 : ((irEquiv (packet7InitialRadius G) L).symm (i 0)).2 = 1
    · simp only [hw1, if_true, mul_one]
      field_simp
      ring
    · simp [hw1]
  · rw [hT0 n _ hn0, coord_nativeSourceUnit_eq_zero_of_not_pair G g 1 L 1 u (fun x hx => by
      have := congrArg Finset.card hx
      rw [hn, Finset.card_pair (phiIdx_false_lt_true x).ne] at this
      omega), mul_zero]

end TiltedIsing.Impl.Reference.Packet7R1
