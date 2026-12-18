-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordFieldMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2EmittedDomination
import Mathlib.Tactic

/-! # One geometric envelope for both emitted field degrees -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Filter
open scoped Topology

/-- The two physical field degrees have one geometric word bound, with
the normalized leg factor retained. The summation includes each emitted
jet label, its position, the ordered root and the full image tuple.
The derivative legs use their native factor `s ^ jetWordOrder`.
Manuscript Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem allWord_emittedFieldEnvelope_mass_le_of_sectorMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ s Ci Cg Cp ρ q x C D : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s Ci Cg Cp)
    (hκ : 0 ≤ κ) (hCi : 0 ≤ Ci) (hCg : 0 < Cg) (hρ : 0 < ρ)
    (hτ : Real.sqrt Cg / ρ ≤ 1/8) (hsmall : 2*(Ci/Cg)*x < 1)
    (hq : q < x) (hC : 0 ≤ C) (hD : 0 < D)
    (B : SourceWord → Raw)
    (hB : ∀ (v : Pt) w n a z,
      ‖B (w.map (fun f => (f.1 + selectedPatchFourierCoord v,f.2))) n a (fun j => z j+v)‖ =
        ‖B w n a z‖)
    (hSector : ∀ {m : ℕ} (typ : Fin m → Fin 3),
      Summable (correctionSectorRow B typ κ ρ s))
    (hOrd : (∑' z, correctionSectorRow B (Fin.elim0 : Fin 0 → Fin 3) κ ρ s z) ≤ q)
    (hMass : ∀ {m : ℕ}, 0 < m → ∀ typ : Fin m → Fin 3,
      (∑' z, correctionSectorRow B typ κ ρ s z) ≤ C * D^m) :
    ∃ A L : ℝ, 0 < A ∧ 0 < L ∧
      ∀ (T : RGTorusShape) {m : ℕ} (w : Fin (m+1) → CoefficientRgEdge) (k : ℕ),
      k = 0 ∨ k = 2 →
        let Γ := Fin m → rgPeriodLattice T.basis
        let I := (Γ × OrderedFieldRoot) × (Fin (k+2) → JetLeg × Pt)
        let M (u : I) := (s ^ jetWordOrder (Prod.fst ∘ u.2) / ((k+2).factorial : ℝ)) *
          vacuumPlanarCorrectionRootEnvelope g B (List.ofFn (vacuumLiftedSourceEdge T w u.1.1))
            (k+2) (Prod.fst ∘ u.2) (Prod.snd ∘ u.2) u.1.2
        Summable M ∧ (∑' u, M u) ≤ A * L^(m+1) * (Real.sqrt s)⁻¹^(k+2) := by
  have hs := G.scale_pos
  let t := min 1 (min (1/(6*D)) ((x-q)/(6*D*(C+1))))
  obtain ⟨ht,_,budget,hbudget,hbudgetS,hbudgetX,hInput⟩ :=
    allWord_inputReserve_of_sectorMass B κ hρ hs hq hC hD hSector hOrd hMass
  have ht' : 0 < t := ht
  have hx : 0 ≤ x := (tsum_nonneg hbudget).trans hbudgetX
  let part (k : ℕ) := s^2 / ρ^(k+2) * (x + (2 : ℝ)^(k+2) * x / (1 - 2*(Ci/Cg)*x))
  have hpart (k : ℕ) : 0 ≤ part k := by unfold part; positivity [sub_pos.mpr hsmall]
  let A := 1 + max (part 0) (part 2)
  let L := 2/t
  refine ⟨A,L,by unfold A; linarith [le_max_left (part 0) (part 2),hpart 0],by unfold L; positivity,?_⟩
  intro T m w k hk Γ I M
  have h := allWord_relativeFieldRoots_mass_le_of_inputReserve G hCi hCg hρ hτ ht hsmall
    budget hbudget hbudgetS hbudgetX B hB hInput (Prod.snd ∘ w) k
  have h' := allWord_emittedFieldMass_le_of_relativeMass g B hB hκ hs T w k h.1
  refine ⟨h'.1,h'.2.trans (h.2.trans ?_)⟩
  have hAk : part k ≤ A := by
    rcases hk with rfl | rfl
    · exact (le_max_left _ _).trans (le_add_of_nonneg_left zero_le_one)
    · exact (le_max_right _ _).trans (le_add_of_nonneg_left zero_le_one)
  calc
    _ = part k * L^(m+1) * (Real.sqrt s)⁻¹^(k+2) := by
      simp only [part,L,t,mul_pow,div_eq_mul_inv,mul_inv_rev,inv_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAk (by positivity)) (by positivity)

/-- Every ordered root uses the same absolute envelope throughout a
section exhaustion. At a contracted root the allocated expression keeps
all labels, even when an allocation assigns them to the same child. -/
theorem allWord_orderedFieldRoot_limit_of_relativeSectors
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ s Ci Cg Cp ρ : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s Ci Cg Cp) (hρ : 0 < ρ)
    {I : Type*} {l : Filter I} (UV : I → SourceWord → Raw) (U B : SourceWord → Raw)
    (hB : ∀ (t : Pt) w n a x,
      ‖B (w.map (fun f => (f.1 + selectedPatchFourierCoord t,f.2))) n a (fun j => x j+t)‖ =
        ‖B w n a x‖)
    (hSector : ∀ {m : ℕ} (typ : Fin m → Fin 3),
      Summable (correctionSectorRow B typ κ ρ s))
    (hUV : ∀ V w n a x, ‖UV V w n a x‖ ≤ ‖B w n a x‖)
    (hU : ∀ w n a x, ‖U w n a x‖ ≤ ‖B w n a x‖)
    (hlim : ∀ w n a x, Tendsto (fun V => UV V w n a x) l (𝓝 (U w n a x)))
    (word : SourceWord) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) (i : OrderedFieldRoot) :
    (∀ V, ‖orderedFieldRoot g (UV V) word i n a x‖ ≤
      vacuumPlanarCorrectionRootEnvelope g B word n a x i) ∧
    Tendsto (fun V => orderedFieldRoot g (UV V) word i n a x) l
      (𝓝 (orderedFieldRoot g U word i n a x)) := by
  have hDatum {r : ℕ} (d : JetKernelOneStepColorDatum (r+1)) :=
    vacuumPlanarAllocatedCorrection_limit_of_histories g d UV U B word hlim hUV hU n a x
      (fun owner α z π => emittedNative_history_summable_of_relativeSectors
        G hρ B hB hSector word d owner (α ∘ π) (z ∘ π))
  rcases i with _ | (d | ⟨r,d⟩)
  · exact ⟨fun V => hUV V word n a x,hlim word n a x⟩
  · simpa only [vacuumPlanar_orderedFieldRoot_unary_eq_allocated,vacuumPlanarCorrectionRootEnvelope]
      using hDatum d.datum
  · exact hDatum d

end TiltedIsing.Impl.RG.Packet3

