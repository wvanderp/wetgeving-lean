import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H03.Bekendmaking
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H04.Voorbereiding
import Wetgeving.Rijk.Arbeidsomstandighedenwet.H03.Raadpleging2026

/-!
# Arbeidsomstandighedenwet, art. 12 lid 3–5: de toezichthouder op bezoek, en een beschikking voor de werknemers

Bron: BWBR0010346, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0010346/2026-07-01>
-/

namespace Wetgeving.Arbeidsomstandighedenwet

/-- Wat een lid van de ondernemingsraad of personeelsvertegenwoordiging bij een bezoek van de toezichthouder wil (art. 12 lid 3). -/
@[artikel "12" 3]
inductive Bezoekrecht where
  /-- a: praten zonder anderen erbij. -/
  | onderVierOgen
  /-- b: meelopen. -/
  | meelopen
  deriving DecidableEq, Repr

/-- Art. 12 lid 3: het moet kunnen. Alleen bij meelopen kan de toezichthouder, en niet de werkgever, bezwaar maken. -/
@[artikel "12" 3]
def Bezoekrecht.mogelijk (bezwaarToezichthouder : Bool) : Bezoekrecht → Bool
  | .onderVierOgen => true
  | .meelopen => !bezwaarToezichthouder

/-- **De werkgever kan een gesprek zonder hem niet verhinderen**, en de toezichthouder kan het niet weigeren. -/
theorem onderVierOgen_altijd (r : Bezoekrecht) : r.mogelijk true = true ↔ r = .onderVierOgen := by cases r <;> decide

/-- Art. 12 lid 4: wie bij een beschikking voor de belanghebbende werknemers optreedt: de ondernemingsraad of personeelsvertegenwoordiging als
die er is. -/
@[artikel "12" 4]
def Onderneming.gesprekspartnerBestuur (o : Onderneming) : Overlegpartner := o.raadpleegt

/-- Art. 12 lid 4 met afdeling 4.1.2 Awb: zijn de werknemers gehoord over een beschikking? `gelegenheid`: hoe elk van beide partijen kon reageren. -/
@[artikel "12" 4]
def werknemersGehoord (o : Onderneming) (horenNodig : Bool) (gelegenheid : Overlegpartner → Awb.Art4_9_Gelegenheid) : Bool :=
  Awb.afdeling4_1_2_voldaan horenNodig {} (gelegenheid o.gesprekspartnerBestuur)

/-- **Met een ondernemingsraad hoeft de inspectie niet alle werknemers te horen, alleen de raad.** Zonder raad helpt het niet om naar een raad te schrijven die er niet is. -/
theorem horen_raadInPlaatsVanWerknemers (n : Nat) (g : Overlegpartner → Awb.Art4_9_Gelegenheid) (hr : g .medezeggenschapsorgaan = .naarKeuze) (hw : g .belanghebbendeWerknemers = .geen) :
    werknemersGehoord ⟨true, n⟩ true g = true ∧ werknemersGehoord ⟨false, n⟩ true g = false := by
  simp only [werknemersGehoord, Onderneming.gesprekspartnerBestuur, Onderneming.raadpleegt, ite_true, Bool.false_eq_true, ite_false, hr, hw]
  decide

/-- Een beschikking op grond van deze wet, gezien vanuit de werknemers (art. 12 lid 5). -/
@[artikel "12" 5]
structure Werknemersbeschikking where
  onderneming : Onderneming
  /-- De bekendmaking volgens de Awb. -/
  bekendmaking : Option Awb.Bekendmaking
  /-- De dag waarop de werkgever haar aan de werknemers meedeelde. -/
  meegedeeld : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 12 lid 5 met art. 3:40 en 3:41 Awb: de dag waarop de beschikking voor de belanghebbende werknemers in werking treedt. Is er een ondernemingsraad of personeelsvertegenwoordiging, dan geldt
gewoon de Awb. -/
@[artikel "12" 5]
def Werknemersbeschikking.werktVanaf (b : Werknemersbeschikking) : Option Dag :=
  let awb := Awb.art3_40_inwerkingtreding .rijk .belanghebbenden b.bekendmaking
  match b.onderneming.gesprekspartnerBestuur with
  | .medezeggenschapsorgaan => awb
  | .belanghebbendeWerknemers => awb.bind fun d => b.meegedeeld.map (max d)

/-- **Houdt de werkgever een beschikking voor zich, dan bindt zij de werknemers niet**, ook al is zij volgens de Awb netjes aan hem gestuurd. Met een ondernemingsraad speelt dat niet. -/
theorem beschikking_verzwegen (n : Nat) (k : Awb.Bekendmaking) : (Werknemersbeschikking.mk ⟨false, n⟩ (some k) none).werktVanaf = none ∧
    (Werknemersbeschikking.mk ⟨true, n⟩ (some k) none).werktVanaf = Awb.art3_40_inwerkingtreding .rijk .belanghebbenden (some k) := by
  constructor
  · simp [Werknemersbeschikking.werktVanaf, Onderneming.gesprekspartnerBestuur, Onderneming.raadpleegt]
  · rfl

/-- Voor de werknemers werkt een beschikking nooit eerder dan de mededeling. -/
theorem beschikking_nietEerder (n : Nat) (k : Option Awb.Bekendmaking) (m d : Nat) (h : (Werknemersbeschikking.mk ⟨false, n⟩ k (some m)).werktVanaf = some d) : m ≤ d := by
  simp only [Werknemersbeschikking.werktVanaf, Onderneming.gesprekspartnerBestuur, Onderneming.raadpleegt, Bool.false_eq_true, ite_false, Option.map_some] at h
  cases ha : Awb.art3_40_inwerkingtreding .rijk .belanghebbenden k with
  | none => simp [ha] at h
  | some x =>
    simp only [ha, Option.bind_some, Option.some.injEq] at h
    exact h ▸ Nat.le_max_right x m

end Wetgeving.Arbeidsomstandighedenwet
