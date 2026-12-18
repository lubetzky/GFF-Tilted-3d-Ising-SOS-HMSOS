-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4InheritedAddress
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSuffixAmplitude

import TiltedIsing.Impl.RG.CommonSignedTreeMarksPencilAddressSeed
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineSeedNorm
public import TiltedIsing.Impl.RG.JetKernelFlowLocalReadout

import TiltedIsing.Impl.RG.JetKernelTrimAdd
import TiltedIsing.Impl.RG.JetKernelSharpCarrySplit

/-! # Linearity at an addressed fixed trim and inherited replacement -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Embedding the mass, slopes and quartic preserves addition on either
localization chart. -/
theorem KernelChart.item4_embed_add (D : KernelChart) (j : ℕ) (l m : JetLocalCoefficients) :
    D.embed j (l.add m) = (D.embed j l).add (D.embed j m) := by
  have he := D.embed_affine j (jetFlowLocalEncode l) (jetFlowLocalEncode m) 1
  cases l
  cases m
  simpa only [one_smul, JetKernel.oneStep_smul_one, jetFlowLocalEncode, jetFlowLocalDecode,
    JetLocalCoefficients.add, Prod.fst_add, Prod.snd_add, Pi.add_def] using
    he

/-- Additivity of the actual fixed trim is available at the norm of the
raw addressed terms. The sine chart subtracts its linear local readout
before applying the sampled trim. -/
theorem KernelChart.item4_rem_add_of_finiteAt (D : KernelChart)
    {K L : JetKernel D.p} {κ b s : ℝ} (hK : K.FiniteAt κ b s) (hL : L.FiniteAt κ b s)
    (hκ : 0 < κ) (hb : 0 < b) (j : ℕ) (hs : s = infraredScale D.shell j) (hv : @JetSamplingKernel.Valid D.sampler D.shell j) :
    D.rem j (K.add L) = (D.rem j K).add (D.rem j L) := by
  subst s
  have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
  letI sampler : JetSamplingKernel := D.sampler
  cases hD : D.loc
  · simpa only [KernelChart.rem, hD] using JetKernel.trim_add_of_finiteAt hK hL hκ hb hs D.shell j hv
  · let t := infraredScale D.shell j
    let E (U : JetKernel D.p) := (D.embed j (U.localReadout t)).smul (-1)
    have hE (U : JetKernel D.p) : (E U).FiniteAt κ b t := by
      obtain ⟨C, _, hC⟩ := D.sineEmbed_normAt_le_at_scale hD j κ b
      have hf : (D.embed j (U.localReadout t)).FiniteAt κ b t :=
        (hC (U.localReadout t)).trans_lt ENNReal.ofReal_lt_top
      exact JetKernel.FiniteAt.smul hf (-1)
    have hsplit : (K.add L).add (E (K.add L)) = (K.add (E K)).add (L.add (E L)) := by
      dsimp only [E]
      rw [JetKernel.FiniteAt.localReadout_add hK hL hκ hb hs t, D.item4_embed_add]
      apply JetKernel.ext_value
      funext n a x
      simp only [JetKernel.add, JetKernel.smul]
      ring
    simp only [KernelChart.rem, hD]
    change ((K.add L).add (E (K.add L))).trim D.shell j = _
    rw [hsplit]
    exact JetKernel.trim_add_of_finiteAt (hK.add (hE K) hs.le) (hL.add (hE L) hs.le) hκ hb hs D.shell j hv

/-- A fixed trim followed by field normalization acts linearly on a
family whose raw term is finite for every direction. -/
theorem KernelChart.item4_normalizedTrim_linear_of_finiteAt
    (D : KernelChart) {E : Type} [AddCommGroup E] [Module ℂ E]
    (L : E →ₗ[ℂ] JetKernel D.p) (j : ℕ) (ζ : ℂ) {κ b s : ℝ}
    (hκ : 0 < κ) (hb : 0 < b) (hs : s = infraredScale D.shell j)
    (hv : @JetSamplingKernel.Valid D.sampler D.shell j) (hL : ∀ v, (L v).FiniteAt κ b s) :
    ∃ T : E →ₗ[ℂ] JetKernel D.p, ∀ v, T v = (D.rem j (L v)).normalize ζ := by
  refine ⟨{
    toFun := fun v => (D.rem j (L v)).normalize ζ
    map_add' := fun v w => ?_
    map_smul' := fun c v => ?_ }, fun _ => rfl⟩
  · change (D.rem j (L (v + w))).normalize ζ =
      ((D.rem j (L v)).normalize ζ).add ((D.rem j (L w)).normalize ζ)
    rw [map_add]
    change (D.rem j ((L v).add (L w))).normalize ζ = _
    rw [D.item4_rem_add_of_finiteAt (hL v) (hL w) hκ hb j hs hv, JetKernel.normalize_add]
  · change (D.rem j (L (c • v))).normalize ζ = ((D.rem j (L v)).normalize ζ).smul c
    rw [map_smul]
    change (D.rem j ((L v).smul c)).normalize ζ = _
    rw [D.rem_smul]
    apply JetKernel.ext_value
    funext n a x
    simp only [JetKernel.normalize, JetKernel.smul]
    ring

/-- The selected child of an inherited ordered contraction can be an
arbitrary algebraic linear family in the direction. Finiteness of
siblings and of the selected inputs justifies the signed sum addition. -/
theorem KernelRoots.item4_endpointMarkedContract_linear_of_finiteAt
    {p : Fin 2 → ℝ × ℝ} {E M : Type} [AddCommGroup E] [Module ℂ E]
    (U : KernelRoots p) {g : JetKernelOneStepPairingData p} {κ b s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) (hb : 0 < b)
    (L : M → E →ₗ[ℂ] JetKernel p) (hU : ∀ i, (U.term i).FiniteAt κ b s)
    (hL : ∀ i v, (L i v).FiniteAt κ b s) (i : EndpointMarkStepIx U.Ix M) :
    ∃ A : E →ₗ[ℂ] JetKernel p, ∀ v, A v = U.endpointMarkedContract g (fun m => L m v) i := by
  refine ⟨{
    toFun := fun v => U.endpointMarkedContract g (fun m => L m v) i
    map_add' := fun v w => ?_
    map_smul' := fun c v => ?_ }, fun _ => rfl⟩
  · change U.endpointMarkedContract g (fun m => L m (v + w)) i = _
    simp only [map_add]
    exact U.item4_endpointMarkedContract_add_of_finiteAt S hb
      (fun m => L m v) (fun m => L m w) hU (fun m => hL m v) (fun m => hL m w) i
  · change U.endpointMarkedContract g (fun m => L m (c • v)) i = _
    simp only [map_smul]
    exact U.item4_endpointMarkedContract_smul g (fun m => L m v) c i

/-- The canonical marked suffix is linear when its birth is linear and
the raw kernels and prepared inputs have the finite norms used by the
additivity lemmas. The selected address is followed through every trim. -/
theorem KernelChart.item4Propagate_linear_of_finiteAt
    (D : KernelChart) {E I : Type} [AddCommGroup E] [Module ℂ E]
    (V : JetKernel D.p) (u : ℕ → JetFlowLocalVector × ℂ)
    (g : ℕ → JetKernelOneStepPairingData D.p) (k N : ℕ) (K : I → E →ₗ[ℂ] JetKernel D.p)
    (κ b c₁ cΓ : ℝ) (hκ : 0 < κ) (hb : 0 < b)
    (hValid : ∀ n < N, @JetSamplingKernel.Valid D.sampler D.shell (k + n + 1))
    (hShell : ∀ n < N, Nonempty (JetKernelTreeShellControl (g (k + n + 1)) κ
      (infraredScale D.shell (k + n + 1)) c₁ cΓ)) :
    let R (n : ℕ) := (D.item4AddressedOut V u g (k + n)).map (D.rem (k + n + 1))
    let H (n : ℕ) : Hist (k + n + 1) := fun l => u l.val
    let U (n : ℕ) := D.rootInput (H n) ((R n).insert (D.oldLocal (H n)))
    let F (n : ℕ) (v : E) := D.item4Propagate V u g k (fun i => K i v) n
    (∀ n < N, ∀ i, ((U n).term i).FiniteAt κ b (infraredScale D.shell (k + n + 1))) →
    (∀ n < N, ∀ v i, (F n v i).FiniteAt κ b (infraredScale D.shell (k + n + 1))) →
    (∀ n < N, ∀ v i, ((D.rem (k + n + 1) (F n v i)).normalize (1 + KernelChart.z (H n))).FiniteAt κ b
      (infraredScale D.shell (k + n + 1))) →
    ∀ i : Item4SuffixIx k I N, ∃ A : E →ₗ[ℂ] JetKernel D.p, ∀ v, A v = F N v i := by
  intro R H U F hOrd hRaw hTrim
  have build : ∀ n ≤ N, ∀ i : Item4SuffixIx k I n, ∃ A : E →ₗ[ℂ] JetKernel D.p, ∀ v, A v = F n v i := by
    intro n
    induction n with
    | zero =>
      intro _ i
      exact ⟨K i, fun _ => rfl⟩
    | succ n ih =>
      intro hn i
      have hn' : n < N := by omega
      obtain ⟨S⟩ := hShell n hn'
      choose L hL using ih hn'.le
      have hTL (a : Item4SuffixIx k I n) :
          ∃ T : E →ₗ[ℂ] JetKernel D.p,
            ∀ v, T v = (D.rem (k + n + 1) (F n v a)).normalize (1 + KernelChart.z (H n)) := by
        obtain ⟨T, hT⟩ := D.item4_normalizedTrim_linear_of_finiteAt (L a) (k + n + 1)
          (1 + KernelChart.z (H n)) hκ hb rfl (hValid n hn')
          (fun v => (hL a v).symm ▸ hRaw n hn' v a)
        exact ⟨T, fun v => (hT v).trans (congrArg
          (fun Z => (D.rem (k + n + 1) Z).normalize (1 + KernelChart.z (H n))) (hL a v))⟩
      choose T hT using hTL
      obtain ⟨A, hA⟩ := (U n).item4_endpointMarkedContract_linear_of_finiteAt S hb T (hOrd n hn')
        (fun a v => (hT a v).symm ▸ hTrim n hn' v a) i
      refine ⟨A, fun v => (hA v).trans ?_⟩
      exact congrArg (fun f => (U n).endpointMarkedContract (g (k + n + 1)) f i) (funext fun a => hT a v)
  exact build N le_rfl

end TiltedIsing.Impl.RG.Packet3
