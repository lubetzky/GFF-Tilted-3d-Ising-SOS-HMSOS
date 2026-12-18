-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4MarkedContactIdent
public import TiltedIsing.Impl.Reference.W4MarkedPlaneTrim
import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior
import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorSupport
import Mathlib.Tactic

/-! # Restorative contacts in the native receiving units -/

public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters
  TiltedIsing.Impl.Grassmann TwoBlock TiltedIsing.Impl.RG.Weak51

/-- At any receiving depth, the removed zero-mode contact with a
two incoming chiralities is the sum of the actual native units
weighted by their limiting density amplitudes. -/
theorem routeB_markedContact_identification_at (G : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (K : JetKernel G.shell.p) (b : ℤˣ → ℂ) (T : ∀ n : ℕ, (Fin (n + 2) → Fin 4) → ℂ)
    (hT0 : ∀ (n : ℕ) (β : Fin (n + 2) → Fin 4), n ≠ 0 → T n β = 0)
    (hTz : ∀ β : Fin 2 → Fin 4, (∑ k, referenceFlavorCharge (β k)) = 0 →
      T 0 β = K.symbol 1 β (fun _ => 0))
    (hR2 : ∀ w : ℤˣ, K.symbol 1 (fun k : Fin 2 => packet7C3SeedJetLabel G w (decide (k = 1)))
      (fun _ => 0) = b w * nativeDivisor G g j) :
    ∀ᶠ L : ℝ in atTop, ∀ _hT : 0 < packet7InitialRadius G / 2 * L,
      ∀ (n : ℕ) (u : Finset (Fin (4 * irDim (packet7InitialRadius G) L))) (hn : u.card = n + 2)
        (i : Fin (n + 2) → Fin (irDim (packet7InitialRadius G) L)) (p : Fin (n + 2) → Bool),
        (∀ k, u.orderEmbOfFin hn k = phiIdx (i k) (p k)) →
        (∀ Z, (basis _).coord u (nativeReceivingLowModeProjection (packet7InitialRadius G) L j Z) =
          (basis _).coord u Z) →
        (∑ k, packet7C3RetainedPhaseSign (!(p k)) •
          referenceDensityShellMomentum (packet7InitialRadius G / 2 * L)
            ((irEquiv (packet7InitialRadius G) L).symm (i k)).1.val) = 0 →
        (∑ k, referenceFlavorCharge (packet7C3SeedJetLabel G
          ((irEquiv (packet7InitialRadius G) L).symm (i k)).2 (p k))) = 0 →
        T n (fun k => packet7C3SeedJetLabel G ((irEquiv (packet7InitialRadius G) L).symm (i k)).2
            (p k)) =
          (∏ k, if p k then (1 : ℂ) else -1) * ((L : ℂ) ^ 2) ^ (n + 1) *
            (b 1 * (basis _).coord u (nativeSourceUnit G g 1 L j) +
              b (-1) * (basis _).coord u (nativeSourceUnit G g (-1) L j)) := by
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
    rw [hTz _ hn', hα, hR2, hu', coord_nativeSourceUnit_pair G g 1 hL j (i 0),
      coord_nativeSourceUnit_pair G g (-1) hL j (i 0), hprod]
    have hne : (1 : ℤˣ) ≠ -1 := by decide
    rcases Int.units_eq_one_or ((irEquiv (packet7InitialRadius G) L).symm (i 0)).2 with hw | hw
    · simp only [hw, ite_true, ite_eq_right hne, mul_zero, neg_zero, add_zero, mul_one]
      field_simp <;> ring
    · simp only [hw, ite_true, ite_eq_right (Ne.symm hne), mul_zero, neg_zero, zero_add, mul_one, pow_one]
      field_simp <;> ring
  · have hnp (x : Fin (irDim (packet7InitialRadius G) L)) :
        u ≠ {phiIdx x false, phiIdx x true} := by
      intro hx
      have h := congrArg Finset.card hx
      rw [hn, Finset.card_pair (phiIdx_false_lt_true x).ne] at h
      omega
    rw [hT0 n _ hn0, coord_nativeSourceUnit_eq_zero_of_not_pair G g 1 L j u hnp,
      coord_nativeSourceUnit_eq_zero_of_not_pair G g (-1) L j u hnp]
    simp

/-- The convergent sum of the removed quadratic constants is the
untrimmed symbol evaluated on the conserving zero-mode test. -/
theorem routeB_removedMarkedConstant_hasSum_of_invariant
    (D : AdaptedInfraredCutoffData) {I : Type*} (deg : I → ℕ)
    (col : ∀ l, Fin (deg l) → Bool × Bool) (dirs : ∀ l, Fin (deg l) → List (Fin 2))
    (M : ∀ l, VectorMeasure ((Fin (deg l) ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (trim : ∀ l, NativePositionTrim (deg l) 1 (dirs l)) (j : ℕ)
    (c : ℕ → ℂ) (K : JetKernel D.shell.p)
    (hInv : PlaneLeafSymbolInv D deg col dirs (markedPush deg M) j c K)
    (β : Fin 2 → Fin 4) (hβ : ∑ k, referenceFlavorCharge (β k) = 0) :
    HasSum (fun l => c 2 * markedTrimLoc D deg col dirs M trim 2 l β) (K.symbol 1 β 0) := by
  have hs : 0 < infraredScale D.shell j :=
    div_pos D.shell.dStar.property (by positivity)
  have hp : ∀ k : Fin 2, momentumNorm (D.A ((0 : Fin 2 → ℝ × ℝ) k)) <
      2 * infraredScale D.shell j := by
    intro _
    simpa [momentumNorm] using mul_pos (by norm_num : (0 : ℝ) < 2) hs
  have hc : ∑ k, infraredPhysicalMomenta D.shell.p β (0 : Fin 2 → ℝ × ℝ) k = 0 := by
    rw [jetPhysicalMomentum_sum, referenceWordMomentum_eq_zero_of_flavorNeutral _ _ hβ]
    simp [jetQuasiMomentum]
  exact (hInv 0 β 0 hp hc).congr_fun fun l =>
    congrArg (c 2 * ·) (markedTrimLoc_eq_planeLabelTerm_zero D deg col dirs M trim β l).symm

/-- The native unit contact reads the reverse of the lattice diagonal
pair. The exchange contributes the exterior sign for either chirality. -/
theorem routeB_nativeContact_pair_of_diagonal
    (D : AdaptedInfraredCutoffData) (K : JetKernel D.shell.p) (q : Fin 2 → ℂ)
    (hDiag : ∀ i, K.symbol 1 ![jetBlackLabel i, jetWhiteLabel i] 0 = q i)
    (w : ℤˣ) :
    K.symbol 1 (fun i : Fin 2 => packet7C3SeedJetLabel D w (decide (i = 1))) 0 =
      -q (referenceLatticeOrientedFlavor D (if w = 1 then 0 else 1)) := by
  let v := referenceLatticeOrientedFlavor D (if w = 1 then 0 else 1)
  let a : Fin 2 → Fin 4 := ![jetBlackLabel v, jetWhiteLabel v]
  let π : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have ha : (fun i : Fin 2 => packet7C3SeedJetLabel D w (decide (i = 1))) = a ∘ π := by
    funext i
    fin_cases i <;> simp [a, π, v, packet7C3SeedJetLabel]
  have hcharge : ∑ i, referenceFlavorCharge (a i) = 0 := by
    have h (t : Fin 2) : ∑ i, referenceFlavorCharge (![jetBlackLabel t, jetWhiteLabel t] i) = 0 := by
      fin_cases t <;> decide
    exact h v
  have hz : jetWordMomentum D.shell.p (fun i => (a i,JetMultiIndex.zero)) + jetQuasiMomentum a 0 = 0 := by
    rw [referenceWordMomentum_eq_zero_of_flavorNeutral _ _ hcharge]
    simp [jetQuasiMomentum]
  have hc : InfraredReciprocalMomentum
      (jetWordMomentum D.shell.p (fun i => (a i,JetMultiIndex.zero)) + jetQuasiMomentum a 0) := by
    rw [hz]
    exact ⟨0, 0, by simp only [Int.cast_zero, mul_zero]; exact Prod.ext rfl rfl⟩
  have hp : (0 : Fin 2 → ℝ × ℝ) ∘ π = 0 := rfl
  rw [ha, ← hp, K.symbol_permute 1 a 0 hc π]
  change (Equiv.Perm.sign π : ℂ) * K.symbol 1 a 0 = -q v
  rw [show K.symbol 1 a 0 = q v from hDiag v]
  simp [π]

/-- The normalized lattice diagonal prescribes the signed native
restoration weights in the outgoing field units. -/
theorem routeB_nativeContact_pair_of_density
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (K : JetKernel D.shell.p)
    (c : Fin 2 → ℂ) (hζ : nativeDivisor D g j ≠ 0)
    (hDiag : ∀ i, K.symbol 1 ![jetBlackLabel i, jetWhiteLabel i] 0 =
      c i * packet7C3Density D g j (packet7C3Chirality (referenceLatticeOrientedFlavor D i)))
    (w : ℤˣ) :
    let i := referenceLatticeOrientedFlavor D (if w = 1 then 0 else 1)
    K.symbol 1 (fun l : Fin 2 => packet7C3SeedJetLabel D w (decide (l = 1))) 0 =
      (-c i * packet7C3Density D g j w / nativeDivisor D g j) * nativeDivisor D g j := by
  intro i
  rw [div_mul_cancel₀ _ hζ, routeB_nativeContact_pair_of_diagonal D K _ hDiag w, neg_mul]
  have hw : packet7C3Chirality (referenceLatticeOrientedFlavor D i) = w := by
    dsimp only [i]
    rw [referenceLatticeOrientedFlavor_involutive]
    rcases Int.units_eq_one_or w with rfl | rfl <;> decide
  rw [hw]

end TiltedIsing.Impl.Reference.Packet7R1
