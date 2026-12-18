-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceTestedMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2SourceTranslation
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordVacuumMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneImageFibre
import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceSubwordDependence
import TiltedIsing.Impl.RG.HmsosRgTorusShape
import Mathlib.Tactic

/-! # Uniform BBF mass from bounded-order relative sectors -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- At a fixed source length the BBF sum is bounded uniformly over all
ordered source tuples. The mass proof only uses sectors through that
length. The zero image of the native absolute series retains precisely
the original rows, with repeated source occurrences still labelled. -/
theorem packet9RouteB_bulkVacuumBBFMass_of_boundedSectors
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ s Ci Cg Cp ρ x : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s Ci Cg Cp)
    (hCi : 0 ≤ Ci) (hCg : 0 < Cg) (hρ : 0 < ρ) (hτ : Real.sqrt Cg / ρ ≤ 1/8)
    (hSmall : 2 * (Ci/Cg) * x < 1)
    (U : SourceWord → Raw) (m : ℕ)
    (hU : ∀ (v : Pt) w n a z,
      ‖U (w.map (fun f => (f.1 + selectedPatchFourierCoord v,f.2))) n a (fun j => z j+v)‖ =
        ‖U w n a z‖)
    (hSector : ∀ {l : ℕ}, l ≤ m+1 → ∀ typ : Fin l → Fin 3,
      Summable (correctionSectorRow U typ κ ρ s))
    (hOrd : (∑' z, correctionSectorRow U (Fin.elim0 : Fin 0 → Fin 3) κ ρ s z) < x) :
    ∃ C : ℝ, ∀ e : Fin (m+1) → CoefficientRgEdge,
      let row (u : BulkVacuumRowIndex (List.ofFn e).length) :=
        ‖bulkVacuumBBFRow g U (List.ofFn e) u‖
      Summable row ∧ (∑' u, row u) ≤ C := by
  obtain ⟨t,A,ht,_,_,hA,hAs,hAx,hInput⟩ :=
    physicalT2_inputReserve_of_sectorMass (m+1) U κ hρ G.scale_pos hSector hOrd
  let B (w : SourceWord) : Raw := if w.length ≤ m+1 then U w else 0
  have hB (v : Pt) (w : SourceWord) (n : ℕ) (a : Fin n → JetLeg) (z : Fin n → Pt) :
      ‖B (w.map (fun f => (f.1 + selectedPatchFourierCoord v,f.2))) n a (fun j => z j+v)‖ =
        ‖B w n a z‖ := by
    simp only [B, List.length_map]
    split
    · exact hU v w n a z
    · rfl
  have hInputB {l : ℕ} (typ : Fin l → Fin 3) (k : ℕ) :
      let child := correctionRelativeSourceMass B (0 : Fin (k+2)) typ κ s
      Summable child ∧
        ((ρ * Real.sqrt s)^(k+2) / s^2) * (∑' z, child z) ≤ t⁻¹^l * A k := by
    intro child
    by_cases h : l ≤ m+1
    · have heq : child = correctionRelativeSourceMass U (0 : Fin (k+2)) typ κ s := by
        funext z
        simp only [child, correctionRelativeSourceMass, B, List.length_ofFn, ite_eq_left h]
      rw [heq]
      exact hInput h typ k
    · have hZero : child = 0 := by
        funext z
        simp [child, correctionRelativeSourceMass, B, h]
      rw [hZero]
      refine ⟨summable_zero,?_⟩
      rw [show (∑' z : CorrectionPositiveWord k l, (0 : CorrectionPositiveWord k l → ℝ) z) = 0 by simp,
        mul_zero]
      exact mul_nonneg (pow_nonneg (inv_nonneg.mpr ht.le) _) (hA k)
  refine ⟨(s^2*x / (1-2*(Ci/Cg)*x)) * (2/t)^(m+1), ?_⟩
  intro e row
  let T := hmsosRgTorusShape 1 1 1
  have hImage := allWord_vacuumImageMass_le_of_inputReserve G hCi hCg hρ hτ ht hSmall
    A hA hAs hAx B hB hInputB T e
  let I := Σ r : ℕ, Σ owner : Fin (m+1) → Fin (r+1), Σ degree : Fin (r+1) → ℕ,
    (Fin m → rgPeriodLattice T.basis) × BulkVacuumDegreeRows (r := r) degree
  let M (v : I) := allWord_vacuumImageRow g B T e v.1 v.2.1 v.2.2.1 v.2.2.2
  let f (u : BulkVacuumRowIndex (List.ofFn e).length) : I :=
    ⟨u.1, u.2.2.1 ∘ Fin.cast List.length_ofFn.symm, u.2.1.degree, 0,
      ⟨u.2.1,rfl⟩, u.2.2.2⟩
  let back (v : I) : BulkVacuumRowIndex (List.ofFn e).length :=
    ⟨v.1, v.2.2.2.2.1.val, v.2.1 ∘ Fin.cast List.length_ofFn, v.2.2.2.2.2⟩
  have hf : Function.Injective f := by
    apply Function.LeftInverse.injective (g := back)
    intro u
    obtain ⟨r,d,owner,z,h⟩ := u
    have ho : (owner ∘ Fin.cast List.length_ofFn.symm) ∘ Fin.cast List.length_ofFn = owner := by
      funext i
      simp
    simp only [f,back,ho]
  have hRow (u : BulkVacuumRowIndex (List.ofFn e).length) : M (f u) = row u := by
    obtain ⟨r,d,owner,z,h⟩ := u
    dsimp only [M, f, row]
    let o : Fin (m+1) → Fin (r+1) := owner ∘ Fin.cast List.length_ofFn.symm
    let F (w : Fin (m+1) → CoefficientRgEdge) :=
      ‖bulkVacuumBBFRow g B (List.ofFn w) ⟨r,d,o ∘ Fin.cast List.length_ofFn,z,h⟩‖
    have ho : o ∘ Fin.cast List.length_ofFn = owner := by
      funext i
      simp [o]
    calc
      _ = F (vacuumLiftedSourceEdge T e 0) :=
        allWord_vacuumImageRow_eq_norm g B T e r o d.degree (0, ⟨⟨d,rfl⟩, z, h⟩)
      _ = F e := congrArg F (vacuumLiftedSourceEdge_zero T e)
      _ = _ := by
        dsimp only [F]
        rw [ho]
        simp only [bulkVacuumBBFRow]
        have hChild i := (item5_subword_sublist (List.ofFn e) owner i).length_le.trans_eq List.length_ofFn
        simp only [B, ite_eq_left (hChild _)]
  have hM₀ (v : I) : 0 ≤ M v := by
    rw [show M v = _ from allWord_vacuumImageRow_eq_norm g B T e v.1 v.2.1 v.2.2.1 v.2.2.2]
    positivity
  exact ⟨(hImage.1.comp_injective hf).congr hRow,
    (tsum_congr fun u => (hRow u).symm).trans_le ((tsum_comp_le_tsum_of_inj hImage.1 hM₀ hf).trans hImage.2)⟩

end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Height

/-- The two lattice summability clauses follow from the
relative sectors of its sign-corrected prefix. -/
theorem packet9RouteBReference_bbf_and_tested_summable_of_sectorReserve
    (D : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (j m : ℕ)
    {κ Ci Cg Cp ρ x : ℝ} (hCi : 0 ≤ Ci) (hCg : 0 < Cg) (hρ : 0 < ρ)
    (hτ : Real.sqrt Cg / ρ ≤ 1/8) (hSmall : 2 * (Ci/Cg) * x < 1) :
    let Z := packet9RouteBReferenceAllOrderTaylorRun D b g c V hfin
    let Q := (routeBRestoreInitialOrdinaryQuartic D g { Z with source := -Z.source }).toPrimitive
    let s := infraredScale (physicalNativeShellChart D).shell j
    let row (e : Fin (m+1) → CoefficientRgEdge) :=
      bulkVacuumBBFRow (Q.paired j) (Q.sourcePrepared j) (List.ofFn e)
    SourceMergerRowBounds (sourceRGRescaledPairing (Q.paired j) s) κ s Ci Cg Cp →
    PhysicalT2SourceCovariant (physicalKernelChart D false).p (Q.sourcePrepared j) →
    (∀ {l : ℕ}, l ≤ m+1 → ∀ typ : Fin l → Fin 3,
      Summable (correctionSectorRow (Q.sourcePrepared j) typ κ ρ s)) →
    (∑' z, correctionSectorRow (Q.sourcePrepared j) (Fin.elim0 : Fin 0 → Fin 3) κ ρ s z) < x →
    (∀ e : Fin (m+1) → CoefficientRgEdge, Summable (fun u => ‖row e u‖)) ∧
    ∀ (a : Fin (m+1) → EdgeSourceProfiles) (k : ℕ+),
      Summable (fun p : Σ e : Fin (m+1) → CoefficientRgEdge, BulkVacuumRowIndex (List.ofFn e).length =>
        ‖(((m+1).factorial : ℂ) * 1 * (-1 : ℂ)^(m+1) *
          ∏ i, packet9LatticeProfiles a k i (p.1 i)) * row p.1 p.2‖) := by
  intro Z Q s row hG hCov hSector hOrd
  obtain ⟨C,hRows⟩ := packet9RouteB_bulkVacuumBBFMass_of_boundedSectors hG hCi hCg hρ hτ
    hSmall (Q.sourcePrepared j) m hCov.norm_translate hSector hOrd
  exact ⟨fun e => (hRows e).1,fun a k =>
    packet9RouteBReference_testedRows_summable_of_uniformBBFMass D b g c V hfin j m 1 a k C hRows⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
