-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordVacuumMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordFieldEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordCorrectionMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldNativeCorrectedBudget
import Mathlib.Tactic

/-! # Common planar growth in the ordered source length -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Weak51
open scoped ENNReal NNReal

/-- Joint planar vacuum and emitted field masses at the same shell. -/
@[expose] def AllWordPlanarEnvelopeAt
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (B : SourceWord → Raw) (s A L : ℝ) : Prop :=
  ∀ (T : RGTorusShape) {m : ℕ} (w : Fin (m+1) → CoefficientRgEdge),
    let Γ := Fin m → rgPeriodLattice T.basis
    let V := Σ r : ℕ, Σ owner : Fin (m+1) → Fin (r+1), Σ degree : Fin (r+1) → ℕ, Γ × BulkVacuumDegreeRows (r := r) degree
    let v (u : V) := allWord_vacuumImageRow g B T w u.1 u.2.1 u.2.2.1 u.2.2.2
    (Summable v ∧ (∑' u, v u) ≤ A * L^(m+1)) ∧
    ∀ k : ℕ, k = 0 ∨ k = 2 →
      let F := (Γ × OrderedFieldRoot) × (Fin (k+2) → JetLeg × Pt)
      let f (u : F) := s ^ jetWordOrder (Prod.fst ∘ u.2) *
        vacuumPlanarCorrectionRootEnvelope g B (List.ofFn (vacuumLiftedSourceEdge T w u.1.1))
          (k+2) (Prod.fst ∘ u.2) (Prod.snd ∘ u.2) u.1.2
      Summable f ∧ (∑' u, f u) ≤ A * L^(m+1) * (Real.sqrt s)⁻¹^(k+2)

/-- The vacuum estimate retains any image weight paid by the rooted
diameter. The guard holds after every translation used to pin the
internal field in the rooted sum. -/
@[expose] def AllWordWeightedVacuumAt
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (B : SourceWord → Raw) (κ s A L : ℝ) : Prop :=
  ∀ (T : RGTorusShape) {m : ℕ} (w : Fin (m+1) → CoefficientRgEdge),
    let Γ := Fin m → rgPeriodLattice T.basis
    ∀ (weight : Γ → ℝ), (∀ γ, 0 ≤ weight γ) →
      (∀ γ (v : Pt), weight γ ≤ Real.exp (κ * Real.sqrt (s * Metric.diam
        (Set.range fun j =>
          rgIntegerDisplacement (selectedPatchFourierCoord (vacuumLiftedSourceEdge T w γ j).1+v))))) →
      let V := Σ r : ℕ, Σ _ : Fin (m+1) → Fin (r+1), Σ degree : Fin (r+1) → ℕ,
        Γ × BulkVacuumDegreeRows (r := r) degree
      let row (u : V) := weight u.2.2.2.1 *
        allWord_vacuumImageRow g B T w u.1 u.2.1 u.2.2.1 u.2.2.2
      Summable row ∧ (∑' u, row u) ≤ A * L^(m+1)

/-- The vacuum and both field degrees spend one joint word reserve.
The vacuum summation includes the allocated histories and source images.
The field summation includes all images, ordered roots, and emitted
positions and jet labels. The output factor `(√s)⁻¹ ^ n` is the
native leg factor at degree `n`. Manuscript Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem allWord_planarEnvelope_mass_le_of_relativeSectors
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
    let t := min 1 (min (1/(6*D)) ((x-q)/(6*D*(C+1))))
    let part (n : ℕ) := (n.factorial : ℝ) * (s^2 / ρ^n) * (x + (2 : ℝ)^n * x / (1-2*(Ci/Cg)*x))
    let L := 2/t
    let A := 1 + max (s^2*x / (1-2*(Ci/Cg)*x)) (max (part 2) (part 4))
    0 < A ∧ 0 < L ∧
      AllWordPlanarEnvelopeAt g B s A L ∧ AllWordWeightedVacuumAt g B κ s A L := by
  intro t part L A
  have hs := G.scale_pos
  obtain ⟨ht,_,budget,hbudget,hbudgetS,hbudgetX,hInput⟩ :=
    allWord_inputReserve_of_sectorMass B κ hρ hs hq hC hD hSector hOrd hMass
  have ht' : 0 < t := ht
  have hx : 0 ≤ x := (tsum_nonneg hbudget).trans hbudgetX
  let vConst := s^2*x / (1-2*(Ci/Cg)*x)
  have hvConst : 0 ≤ vConst := by unfold vConst; positivity [sub_pos.mpr hsmall]
  have hvA : vConst ≤ A := (le_max_left _ _).trans (le_add_of_nonneg_left zero_le_one)
  have hL : 0 < L := div_pos (by norm_num) ht'
  have hWeighted : AllWordWeightedVacuumAt g B κ s A L := by
    intro T m w Γ weight hw₀ hw V row
    have hVac := allWord_vacuumImageWeightedMass_le_of_inputReserve G hCi hCg hρ hτ ht hsmall
      budget hbudget hbudgetS hbudgetX B hB hInput T w weight hw₀ hw
    exact ⟨hVac.1,hVac.2.trans (mul_le_mul_of_nonneg_right hvA (pow_nonneg hL.le _))⟩
  refine ⟨hvConst.trans_lt (lt_of_le_of_lt (le_max_left _ _) (lt_add_of_pos_left _ zero_lt_one)),
    hL,?_,hWeighted⟩
  intro T m w Γ V v
  have hVac := allWord_vacuumImageMass_le_of_inputReserve G hCi hCg hρ hτ ht hsmall
    budget hbudget hbudgetS hbudgetX B hB hInput T w
  refine ⟨⟨hVac.1,hVac.2.trans (mul_le_mul_of_nonneg_right hvA (pow_nonneg hL.le _))⟩,?_⟩
  intro k hk F f
  have hRoots := allWord_relativeFieldRoots_mass_le_of_inputReserve G hCi hCg hρ hτ ht hsmall
    budget hbudget hbudgetS hbudgetX B hB hInput (Prod.snd ∘ w) k
  have hField := allWord_emittedFieldMass_le_of_relativeMass g B hB hκ hs T w k hRoots.1
  have hPart : part (k+2) ≤ A := by
    apply le_trans _ ((le_max_right _ _).trans (le_add_of_nonneg_left zero_le_one))
    rcases hk with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  let M (u : F) := (s ^ jetWordOrder (Prod.fst ∘ u.2) / ((k+2).factorial : ℝ)) *
    vacuumPlanarCorrectionRootEnvelope g B (List.ofFn (vacuumLiftedSourceEdge T w u.1.1))
      (k+2) (Prod.fst ∘ u.2) (Prod.snd ∘ u.2) u.1.2
  have hNorm (u : F) : f u = ((k+2).factorial : ℝ) * M u := by
    unfold f M
    field_simp
  have hM : Summable M := hField.1
  refine ⟨(hM.mul_left _).congr (fun u => (hNorm u).symm),?_⟩
  simp_rw [hNorm]
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left (hField.2.trans hRoots.2) (by positivity)).trans ?_
  calc
    _ = part (k+2) * L^(m+1) * (Real.sqrt s)⁻¹^(k+2) := by
      simp only [part,L,t,mul_pow,div_eq_mul_inv,mul_inv_rev,inv_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPart (pow_nonneg hL.le _)) (by positivity)

/-- The positive marked outer budget and the compensated ordinary
budget give common numerical constants before a moving chart, source
word or torus is supplied. The native shell uses half the outer scale.
The outgoing envelope expands each retained allocation before summing
its relative images and fields. -/
theorem allWord_planarEnvelope_mass_le_of_outerCaps
    {s κ ρ Ci Cg Co Cn Gn Cp x : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hCi : 0 ≤ Ci) (hCg : 0 < Cg) (hCn : 0 ≤ Cn) (hGn : 0 < Gn) (hx : 0 < x)
    (hUnary : 1 / Real.sqrt 2 + Real.sqrt Cg / ρ ≤ 4/5)
    (hBranch : 1 / Real.sqrt 2 + 4*(Real.sqrt Cg / ρ) ≤ 1)
    (hNative : Real.sqrt Gn / ρ ≤ 1/8)
    (hSmallOuter : (Ci/Cg)*x ≤ 1/4) (hSmallNative : 2*(Cn/Gn)*(40*x) < 1)
    (c : {u : ℝ // 0 < u}) (σ : ℝ≥0) (hσ : 0 < σ)
    (Bmax : ℝ≥0∞) (hBmax : Bmax < ⊤)
    (hDegree : 2*ρ*Real.sqrt s / min 1 c.val < 1) :
    ∃ A L : ℝ, 0 < A ∧ 0 < L ∧
      ∀ [LinearOrder FieldOccurrence] (O : AdaptedInfraredCutoffData)
        (hScale : infraredScale O.shell 0 = s) (V : JetKernel O.shell.p)
        (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
        (hw : ∀ d S m, w (S.image (firstBulkFieldTranslation d)) (movingMultiIndexShift d m) = w S m)
        (a : {u : ℝ // 0 < u}) (hSpatial : κ * Real.sqrt s ≤ a.val)
        (hMarked : firstBulkSourceMarkedNorm w a c σ ≤ Bmax)
        (hV : V.normAt κ ρ (infraredScale O.shell 0) ≤ ENNReal.ofReal x)
        (G : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
          κ (infraredScale O.shell 0) Ci Cg)
        (hpoint : ∀ u v : JetLeg × Pt,
          ‖(sourceRGShellPairing O (movingNativeCorrectionSymbol O)).value u v‖ *
            jetKernelOneStepLineWeight κ (infraredScale O.shell 0) (u.2-v.2) ≤
              Co * (infraredScale O.shell 0) ^ (1+(u.1.2.order+v.1.2.order)))
        (g : JetKernelOneStepPairingData O.shell.p)
        (N : SourceMergerRowBounds (sourceRGRescaledPairing g (infraredScale O.shell 0/2))
          κ (infraredScale O.shell 0/2) Cn Gn Cp),
        let E : SourceWord → Raw := fun u => match u with
          | [] => V.value
          | f :: fs => firstStepOrderedSourceEndpoint w O.shell.p (f,fs)
        let gc := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
        AllWordPlanarEnvelopeAt g (vacuumPlanarCorrectedCoefficientEnvelope gc E) (s/2) A L ∧
          AllWordWeightedVacuumAt g (vacuumPlanarCorrectedCoefficientEnvelope gc E) κ (s/2) A L := by
  let d := 2*ρ*Real.sqrt s / min 1 c.val
  have hd : 0 ≤ d :=
    div_nonneg (by positivity) (le_min zero_le_one c.property.le)
  obtain ⟨C,D,hC,hD,hGeom⟩ := vacuumPlanar_expandedCorrectionSector_geometric_of_outerCaps
    hs hd hDegree hx.le (div_nonneg hCi hCg.le) (div_nonneg (Real.sqrt_nonneg _) hρ.le)
    hSmallOuter Bmax hBmax c σ hσ
  let t := min 1 (min (1/(6*D)) ((40*x-38*x)/(6*D*(C+1))))
  let part (n : ℕ) := (n.factorial : ℝ) * ((s/2)^2 / ρ^n) * (40*x + (2 : ℝ)^n * (40*x) / (1-2*(Cn/Gn)*(40*x)))
  let L := 2/t
  let AC := (s/2)^2*(40*x) / (1-2*(Cn/Gn)*(40*x))
  let A := 1 + max AC (max (part 2) (part 4))
  have hAC : 0 ≤ AC := by unfold AC; positivity [sub_pos.mpr hSmallNative]
  have hg : 0 < 40*x-38*x := by linarith
  have ht : 0 < t := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hA : 0 < A := hAC.trans_lt ((le_max_left _ _).trans_lt (lt_add_of_pos_left _ zero_lt_one))
  refine ⟨A,L,hA,div_pos (by norm_num) ht,?_⟩
  intro inst O hScale V w hw a hSpatial hMarked hV G hpoint g N E gc
  have hDg : 2*ρ*Real.sqrt (infraredScale O.shell 0)/min 1 c.val ≤ d := by rw [hScale]
  have hDg' : 2*ρ*Real.sqrt (infraredScale O.shell 0)/min 1 c.val < 1 := hDg.trans_lt hDegree
  obtain ⟨hSector,hOrd,hTranslate⟩ := emittedNative_correctedSectorBudgets_of_outerCaps
    O V w hw a c σ hσ Bmax hBmax hMarked hρ hx G hpoint (hScale.symm ▸ hSpatial)
    (hScale.symm ▸ hs₁) hV hUnary hBranch hDg' hSmallOuter
  have hMass {m : ℕ} (hm : 0 < m) (typ : Fin m → Fin 3) :=
    (hGeom O V a w hw hMarked hρ G hpoint (hScale.symm ▸ hSpatial) (hScale.symm ▸ hs₁)
      hV hUnary hBranch hScale.ge hDg le_rfl le_rfl hm typ).2
  have h := allWord_planarEnvelope_mass_le_of_relativeSectors N hκ hCn hGn hρ hNative hSmallNative
    (q := 38*x) (by linarith) hC.le hD (vacuumPlanarCorrectedCoefficientEnvelope gc E)
    hTranslate hSector hOrd (fun hm typ => hMass hm typ)
  have hr : infraredScale O.shell 0/2 = s/2 := congrArg (· / 2) hScale
  simp only [hr] at h
  exact h.2.2

end TiltedIsing.Impl.RG.Packet3

