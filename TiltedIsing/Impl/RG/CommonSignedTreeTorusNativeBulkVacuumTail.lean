-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumImages
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumSpatialMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOrderedTranslation
import TiltedIsing.Impl.RG.JetKernelOneStepInputMass
import Mathlib.Tactic

/-! # Counted bulk-image tail on the actual first native kernel input -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Weak51
open scoped ENNReal NNReal

private theorem ordinaryVacuumChild_relativeMass
    {p : Fin 2 → ℝ × ℝ} (V : JetKernel p) (U : SourceWord → Raw) (hU : U [] = V.value)
    {κ ρ s : ℝ} (hV : V.FiniteAt κ ρ s) (hρ : 0 < ρ) (hs : 0 < s)
    {r m : ℕ} (owner : Fin m → Fin (r + 1)) (d : SourceRGVacuumColorDatum (r + 1))
    (i : Fin (r + 1)) (hi : i ∉ Finset.univ.image owner) (edgeType : Fin m → Fin 3) :
    let child := bulkVacuumRawChild U κ s owner d i edgeType
    Summable child ∧ (∑' y, child y) =
      ((d.family.words i).length.factorial : ℝ) * bulkVacuumOrdinaryDegree V κ s d i := by
  intro child
  let t : Fin (d.family.words i).length := ⟨0, by rw [d.length]; omega⟩
  let P := {z : Fin (d.family.words i).length → JetLeg × Pt // (z t).2 = 0}
  let T := {j : Fin m // owner j = i}
  let emptyLabels : IsEmpty T := ⟨fun j => hi (Finset.mem_image.mpr ⟨j.val, Finset.mem_univ _, j.property⟩)⟩
  let F (y : P) :=
    let α := fun k => (y.val k).1
    let x := fun k => (y.val k).2
    ((s ^ 2)⁻¹ * jetPositionWeight κ s x) *
      ‖if d.mask i α then (1 : ℂ) * (V.rescaleJets s).value (d.family.words i).length α x else 0‖
  have hF : Summable F ∧ (∑' y, F y) =
      (s ^ 2)⁻¹ * ((d.family.words i).length.factorial : ℝ) * bulkVacuumOrdinaryDegree V κ s d i := by
    have h := hV.masked_joint_of_length hρ hs (d.family.words i).length (d.degree i)
      (d.length i) t 1 (d.mask i)
    refine ⟨h.1, ?_⟩
    rw [show (∑' y, F y) = (s ^ 2)⁻¹ * ‖(1 : ℂ)‖ * ((d.family.words i).length.factorial : ℝ) *
      bulkVacuumOrdinaryDegree V κ s d i from h.2, norm_one, mul_one]
  have hnil (e : T → CoefficientRgEdge) : bulkVacuumAllocatedWord owner i e = [] := by
    unfold bulkVacuumAllocatedWord
    rw [List.filterMap_eq_nil_iff]
    intro j _
    have hj : owner j ≠ i := fun he => hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, he⟩)
    simp [hj]
  have he (y : P × (T → Pt)) : child y = s ^ 2 * F y.1 := by
    simp only [child, F, bulkVacuumRawChild, Set.range_eq_empty, Set.union_empty, hnil, hU, one_mul,
      JetKernel.rescaleJets, jetPositionWeight, jetKernelOneStep_diameter_eq_range,
      Function.comp_def]
    by_cases hm : d.mask i (fun k => (y.1.val k).1)
    · simp only [ite_eq_left hm]
      field_simp [hs.ne']
    · simp only [ite_eq_right hm, mul_zero, norm_zero, zero_mul]
  let E := Equiv.prodUnique P (T → Pt)
  have he' : child = (fun y => s ^ 2 * F y) ∘ E := funext he
  rw [he']
  refine ⟨E.summable_iff.mpr (hF.1.mul_left _), ?_⟩
  refine (E.tsum_eq (fun y => s ^ 2 * F y)).trans ?_
  rw [tsum_mul_left, hF.2, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ (by positivity : s ^ 2 ≠ 0), one_mul]

/-- On the actual ordered first-step input, the first native-shell
children have the translation law used by the bulk vacuum lift. -/
theorem physicalKernelChart_nativeSourceInput_translate_of_markedNorm
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (O : AdaptedInfraredCutoffData) (V₀ : JetKernel O.shell.p)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (hρ : 0 < ρ)
    (hnorm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q K L M sites y) a c ρ < ⊤)
    (v : ℕ → JetFlowLocalVector) (l : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (e : SourceWord) (t : Pt) :
    let w := movingFirstStepBulkKernel Q K L M sites y
    let U₀ : SourceWord → Raw := fun f => match f with
      | [] => V₀.value
      | g :: gs => firstStepOrderedSourceEndpoint w O.shell.p (g, gs)
    let D := physicalKernelChart (movingNativeChart O) false
    let V := physicalNativeUVBulkKernel O V₀
    let u := D.generated V v 0
    let R₀ := fun e : PosWord => physicalNativeUVBulkSource O U₀ (e.1 :: e.2)
    let U := D.sourceInput u R₀ l
    let shift (f : CoefficientRgEdge) := (f.1 + selectedPatchFourierCoord t, f.2)
    SourceRGRawTranslates D.p t (U (e.map shift)) (U e) := by
  intro w U₀ D V u R₀ U shift
  have h := physicalKernelChart_nativeSourceInput_zero O V₀ U₀ v l
  change U = _ at h
  have hU : U = physicalNativeUVBulkSource O U₀ := by
    rw [h]
    funext f
    cases f with
    | nil => exact (physicalNativeUVBulkSource_nil O V₀ U₀ rfl).symm
    | cons i is => rfl
  rw [hU]
  exact physicalNativeUVBulkSource_translate_of_markedNorm Q K L M sites y O V₀ a c ρ hρ hnorm e t

/-- The full signed first-shell bulk vacuum on the corrected input has
an absolute nonzero-image tail from its normalized child masses.
The spatial estimate uses the full lifted contraction tree. The sums
range jointly over colours, degrees, connected orders and relative source images. The untrimmed
corrected ordinary kernel supplies the masked child norm, and the
positive concatenated words use the corrected ordered source endpoint.
Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalNativeUVBulkVacuum_tail_of_childMasses
    {κ H lo : ℝ} (hκ : 0 < κ) (hH : 0 < H) (hlo : 0 < lo) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (O : AdaptedInfraredCutoffData) (V₀ : JetKernel O.shell.p) (U₀ : SourceWord → Raw)
        (v : ℕ → JetFlowLocalVector) (l : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
        (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
        ∀ (e : CoefficientRgEdge),
        let D := physicalKernelChart (movingNativeChart O) false
        let V := physicalNativeUVBulkKernel O V₀
        let u := D.generated V v 0
        let g := D.pair u.1
        let R₀ := fun e : PosWord => physicalNativeUVBulkSource O U₀ (e.1 :: e.2)
        let U := D.sourceInput u R₀ l
        let s := infraredScale D.shell 0
        lo ≤ (T.scale : ℝ) * s →
        ∀ {ρ Cgram Cint Cpoint x : ℝ}, 0 < ρ → 0 < Cgram → 0 ≤ Cint → 0 ≤ Cpoint → 0 ≤ x →
        V.FiniteAt κ ρ s → 4 * Real.sqrt Cgram ≤ ρ →
        let lam := max (Cpoint / Cgram) (Cint / Cgram)
        2 * lam * x < 1 →
        ∀ (B A : ℕ → ℝ), (∀ n, 0 ≤ B n) → (∀ n, 0 ≤ A n) →
        Summable A → (∑' n, A n) ≤ x →
        (∀ n, (ρ * Real.sqrt s) ^ (n + 2) * (V.degreeNorm κ s n).toReal / s ^ 2 ≤ A n) →
        (∀ n, (8 * Real.sqrt (Cgram * s)) ^ (n + 2) * B n ≤ A n) →
        let Γ := torusFirstStepModePeriodLattice T
        let f (γ : Γ) := (repeatedSourceImageEquiv Γ e γ).val
        let word (γ : Γ) : SourceWord := [e, f γ]
        let row (γ : Γ) (i : BulkVacuumRowIndex 2) := bulkVacuumBBFRow g U (word γ) i
        (G : JetKernelTreeShellControl g κ s Cint Cgram) →
        (∀ a b : JetLeg × Pt, ‖g.value a b‖ * jetKernelOneStepLineWeight κ s (a.2 - b.2) ≤
          Cpoint * s ^ (1 + (a.1.2.order + b.1.2.order))) →
        (∀ u t n α x,
          ‖U (u.map (fun a => (a.1 + selectedPatchFourierCoord t, a.2))) n α (fun j => x j + t)‖ =
            ‖U u n α x‖) →
        (∀ γ r (owner : Fin 2 → Fin (r + 1)) (d : SourceRGVacuumColorDatum (r + 1)) (i : Fin (r + 1)),
          i ∈ Finset.univ.image owner →
          let child := bulkVacuumRawChild U κ s owner d i (fun j => ((word γ).get j).2)
          Summable child ∧ (∑' y, child y) ≤ ((d.family.words i).length.factorial : ℝ) * B (d.degree i)) →
        let coeff (γ : Γ) := connectedScalar g U (word γ)
        let decay := Real.exp (-c * Real.sqrt ((T.scale : ℝ) * s))
        let M := 4 * x / (1 - 2 * lam * x)
        let Γ' := {γ : Γ // γ ≠ 0}
        Summable (fun i : Γ × BulkVacuumRowIndex 2 => ‖row i.1 i.2‖) ∧
        HasSum (fun i : Γ × BulkVacuumRowIndex 2 => row i.1 i.2) (∑' γ, coeff γ) ∧
        Summable (fun γ => ‖coeff γ‖) ∧
        (∑' i : Γ' × BulkVacuumRowIndex 2, ‖row i.1.val i.2‖) ≤ M * C * decay ∧
        (∑' γ : Γ', ‖coeff γ.val‖) ≤ M * C * decay ∧
        (∑' γ, coeff γ) = connectedScalar g U [e,e] + ∑' γ : Γ', coeff γ.val := by
  obtain ⟨C, c, hC, hc, hTail⟩ := bulkVacuumBBFRows_repeatedImages_of_weightedMass
    (div_pos hκ (by positivity : 0 < Real.sqrt 2)) hH hlo
  refine ⟨C, c, hC, hc, ?_⟩
  intro O V₀ U₀ v l T hT e D V u g R₀ U s hstop ρ Cgram Cint Cpoint x
    hρ hg hi hp hx hV hρg lam hsmall B A hB hA hAS hAx hOrdinary hMarked
    Γ f word row G hpoint hU hChild coeff decay M Γ'
  have hs : 0 < s := div_pos (movingNativeChart O).shell.dStar.property (by positivity)
  have hlam : 0 ≤ lam := (div_nonneg hp hg.le).trans (le_max_left _ _)
  have hM : 0 ≤ M := div_nonneg (by positivity) (sub_nonneg.mpr hsmall.le)
  apply hTail g U T hT s hs hstop e M hM
  intro γ
  let w := Real.exp (κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter
    (Fin.cons e (fun _ : Fin 1 => f γ))))
  have hsum := bulkVacuumBBFRows_weightedMass_of_degreeMass g U (word γ)
    w 1 lam x (Real.exp_nonneg _) zero_le_one hlam hx hsmall A hA hAS hAx
    (fun r owner degree => by
      have h := bulkVacuumDegreeRows_mass_le_of_historyMass g U V (word γ) (by simp [word])
         (w := w) hρ hs hg hi hp (Real.exp_nonneg _) hV hρg B A hB hOrdinary hMarked r owner degree
      dsimp only at h
      simp only [one_pow, mul_one]
      apply h
      intro d history
      obtain ⟨d, rfl⟩ := d
      let N (i : Fin (r + 1)) := if i ∈ Finset.univ.image owner then B (d.degree i)
        else bulkVacuumOrdinaryDegree V κ s d i
      have hMass := bulkVacuumBBFRow_spatial_mass_le_of_childMasses
        g U G hpoint (word γ) (0 : Fin 2) hU r owner d history N (fun i => by
          by_cases hi : i ∈ Finset.univ.image owner
          · have hc := hChild γ r owner d i hi
            refine ⟨hc.1, ?_⟩
            change (∑' y, bulkVacuumRawChild U κ s owner d i (fun j => ((word γ).get j).2) y) ≤
              (d.family.words i).length.factorial * N i
            rw [show N i = B (d.degree i) from ite_eq_left hi]
            exact hc.2
          · have hUzero : U [] = V.value := congrFun
              (physicalKernelChart_nativeSourceInput_zero O V₀ U₀ v l) []
            have h := ordinaryVacuumChild_relativeMass V U hUzero hV hρ hs owner d i hi
              (fun j => ((word γ).get j).2)
            simpa only [N, ite_eq_right hi] using ⟨h.1, h.2.le⟩)
      have htuple : (word γ).get = Fin.cons e (fun _ : Fin 1 => f γ) := by
        funext k
        fin_cases k <;> rfl
      dsimp only at hMass
      rw [htuple] at hMass
      exact hMass)
  refine ⟨hsum.1, hsum.2.trans_eq ?_⟩
  change x * (2 * 1) ^ 2 / (1 - 2 * lam * x) = M
  unfold M
  ring

end TiltedIsing.Impl.RG.Packet3

