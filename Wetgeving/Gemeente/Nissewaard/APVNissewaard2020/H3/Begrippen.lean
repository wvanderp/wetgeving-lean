import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.Basis.Besluit
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H3.Verwijzingen
import Wetgeving.Rijk.Gemeentewet.H10.College

/-!
# Hoofdstuk 3, afdeling 1 — Begripsbepalingen (3:1, 3:2, 3:2a)

Brontekst: `bron/tekst/H3.md`.

* 3:1 schakelt vijf algemene artikelen uit hoofdstuk 1 uit. We bewijzen dat elk uitgeschakeld
  artikel in hoofdstuk 3 een eigen vervanger heeft, en dat 1:4 (voorschriften en beperkingen)
  blijft gelden.
* 3:2 definieert de begrippen. De definities zijn begripsmatig (wat is "bedrijfsmatig",
  "seksuele handelingen"?). Die feiten zijn velden (parameters); de definities zelf leggen
  alleen de logische samenhang vast. We bewijzen de inclusies
  escortbedrijf ⊆ prostitutiebedrijf ⊆ seksbedrijf.

**Interpretatiekeuze (kringdefinitie).** "seksbedrijf" verwijst naar vertoningen "in een
seksinrichting", en "seksinrichting" is "onderdeel van een seksbedrijf". Die kring breken we
door "in een seksinrichting" bij de vertoningen te lezen als "in een voor het publiek
toegankelijke besloten ruimte" (veld `vertoningInBeslotenRuimte`).

**Interpretatiekeuze (raamprostitutie).** 3:5 gebruikt "raamprostitutiebedrijf", maar 3:2
definieert dat niet. We nemen het op als een gegeven veld `raam` van de activiteit.
-/

namespace Wetgeving.APVNissewaard2020.H3

open Wetgeving.APVNissewaard2020

/-! ## APV 3:1 Afbakening -/

/-- APV 3:1: "De artikelen 1:2 en 1:5 tot en met 1:8 zijn niet van toepassing op het bij of
krachtens dit hoofdstuk bepaalde." -/
@[artikel "3:1"]
def art3_1_nietVanToepassing : List ArtNr := [⟨1, 2, 0⟩, ⟨1, 5, 0⟩, ⟨1, 6, 0⟩, ⟨1, 7, 0⟩, ⟨1, 8, 0⟩]

/-- Welk artikel uit hoofdstuk 3 de plaats inneemt van een door 3:1 uitgeschakeld artikel
(interpretatie, toelichting bij APV 3:1):
* 1:2 beslistermijn → 3:3 lid 3 (twaalf weken, plus ten hoogste twaalf);
* 1:5 persoonlijk karakter → 3:3 lid 6 en 7 (op naam, niet overdraagbaar);
* 1:6 intrekking → 3:9;
* 1:7 termijnen (onbepaalde tijd) → 3:3 lid 6 (bepaalde tijd);
* 1:8 weigeringsgronden → 3:7. -/
@[artikel "3:1"]
def art3_1_vervanger : ArtNr → Option ArtNr
  | ⟨1, 2, 0⟩ => some ⟨3, 3, 0⟩
  | ⟨1, 5, 0⟩ => some ⟨3, 3, 0⟩
  | ⟨1, 6, 0⟩ => some ⟨3, 9, 0⟩
  | ⟨1, 7, 0⟩ => some ⟨3, 3, 0⟩
  | ⟨1, 8, 0⟩ => some ⟨3, 7, 0⟩
  | _ => none

/-- Elk door 3:1 uitgeschakeld artikel bestaat (en is niet vervallen) en heeft een vervanger
in hoofdstuk 3, die zelf ook bestaat. -/
theorem art3_1_elk_uitgesloten_artikel_vervangen :
    ∀ a ∈ art3_1_nietVanToepassing,
      (opbouw a).isSome ∧ ∃ b, art3_1_vervanger a = some b ∧ b.h = 3 ∧ (opbouw b).isSome := by
  decide

/-- 3:1 noemt 1:4 (voorschriften en beperkingen) niet: dat artikel blijft dus gelden voor
vergunningen uit hoofdstuk 3. 3:7 lid 1 onder f en 3:8 lid 1 onder g gaan daar ook van uit. -/
theorem art3_1_artikel_1_4_blijft : ⟨1, 4, 0⟩ ∉ art3_1_nietVanToepassing := by decide

/-! ## APV 3:2 Definities -/

/-- De feiten over een activiteit die de definities van 3:2 gebruiken. Wat "bedrijfsmatig" of
"seksuele handelingen" is, laat de APV open: dat zijn hier gegeven velden. -/
structure Activiteit where
  /-- Er wordt bedrijfsmatig gelegenheid gegeven tot prostitutie. -/
  gelegenheidTotProstitutie : Bool
  /-- … en wel in de vorm van bemiddeling tussen klant en prostituee. -/
  viaBemiddeling : Bool
  /-- Er wordt bedrijfsmatig gelegenheid gegeven tot het verrichten van seksuele handelingen
  voor een ander tegen betaling. -/
  gelegenheidTotSeksueleHandelingen : Bool
  /-- Er worden bedrijfsmatig vertoningen van erotisch-pornografische aard tegen betaling
  aangeboden. -/
  erotischeVertoningen : Bool
  /-- … in een voor het publiek toegankelijke besloten ruimte (zie de interpretatiekeuze
  over de kringdefinitie bovenaan). -/
  vertoningInBeslotenRuimte : Bool
  /-- Het gaat om raamprostitutie (begrip uit 3:5, niet gedefinieerd in 3:2). -/
  raam : Bool := false
  deriving DecidableEq, Repr

/-- APV 3:2 "prostitutiebedrijf: de activiteit, bestaande uit het bedrijfsmatig gelegenheid
geven tot prostitutie". -/
@[artikel "3:2"]
def art3_2_prostitutiebedrijf (a : Activiteit) : Prop := a.gelegenheidTotProstitutie = true

/-- APV 3:2 "escortbedrijf: de activiteit, bestaande uit het bedrijfsmatig gelegenheid geven tot
prostitutie in de vorm van bemiddeling tussen klant en prostituee". -/
@[artikel "3:2"]
def art3_2_escortbedrijf (a : Activiteit) : Prop :=
  a.gelegenheidTotProstitutie = true ∧ a.viaBemiddeling = true

/-- APV 3:2 "seksbedrijf: de activiteit, bestaande uit het bedrijfsmatig gelegenheid geven tot
prostitutie of tot het verrichten van seksuele handelingen voor een ander tegen betaling of uit
het bedrijfsmatig aanbieden van vertoningen van erotisch-pornografische aard in een
seksinrichting tegen betaling". -/
@[artikel "3:2"]
def art3_2_seksbedrijf (a : Activiteit) : Prop :=
  a.gelegenheidTotProstitutie = true ∨ a.gelegenheidTotSeksueleHandelingen = true ∨
    (a.erotischeVertoningen = true ∧ a.vertoningInBeslotenRuimte = true)

instance : DecidablePred art3_2_prostitutiebedrijf := fun a => by
  unfold art3_2_prostitutiebedrijf; infer_instance
instance : DecidablePred art3_2_escortbedrijf := fun a => by
  unfold art3_2_escortbedrijf; infer_instance
instance : DecidablePred art3_2_seksbedrijf := fun a => by
  unfold art3_2_seksbedrijf; infer_instance

/-- Elk escortbedrijf is een prostitutiebedrijf. -/
theorem art3_2_escort_is_prostitutiebedrijf (a : Activiteit) :
    art3_2_escortbedrijf a → art3_2_prostitutiebedrijf a := fun h => h.1

/-- Elk prostitutiebedrijf is een seksbedrijf. Daardoor gelden de regels voor "alle
seksbedrijven" (3:3 vergunningplicht, 3:12, 3:13) ook voor prostitutiebedrijven. -/
theorem art3_2_prostitutiebedrijf_is_seksbedrijf (a : Activiteit) :
    art3_2_prostitutiebedrijf a → art3_2_seksbedrijf a := Or.inl

/-- Niet elk seksbedrijf is een prostitutiebedrijf: een besloten erotische vertoning (zoals een
seksbioscoop of peepshow) is een seksbedrijf zonder prostitutie. -/
def voorbeeldVertoning : Activiteit :=
  ⟨false, false, false, true, true, false⟩

theorem art3_2_seksbedrijf_niet_altijd_prostitutie :
    art3_2_seksbedrijf voorbeeldVertoning ∧ ¬ art3_2_prostitutiebedrijf voorbeeldVertoning := by
  decide

/-- Erotische vertoningen buiten een besloten ruimte (bijvoorbeeld via internet) maken volgens
3:2 geen seksbedrijf. -/
theorem art3_2_vertoning_buiten_inrichting_geen_seksbedrijf :
    ¬ art3_2_seksbedrijf ⟨false, false, false, true, false, false⟩ := by decide

@[artikel "3:2"]
def art3_2_advertentie (commercieel inMedium brengtSeksbedrijfOfProstitueeOnderAandacht : Bool) :
    Bool :=
  commercieel && inMedium && brengtSeksbedrijfOfProstitueeOnderAandacht

@[artikel "3:2"]
def art3_2_beheerder (a : Activiteit)
    (natuurlijkPersoon aangesteldDoorExploitant feitelijkeLeiding : Bool) : Bool :=
  decide (art3_2_seksbedrijf a) && natuurlijkPersoon && aangesteldDoorExploitant && feitelijkeLeiding

@[artikel "3:2"]
def art3_2_exploitant (a : Activiteit)
    (voorEigenRekeningEnRisico bestuurder bevoegdeNatuurlijkeVertegenwoordiger
      voorRekeningEnRisicoRechtspersoon : Bool) : Bool :=
  decide (art3_2_seksbedrijf a) &&
    (voorEigenRekeningEnRisico ||
      ((bestuurder || bevoegdeNatuurlijkeVertegenwoordiger) && voorRekeningEnRisicoRechtspersoon))

@[artikel "3:2"]
def art3_2_klant (afnameSeksueleDienst aanbodExploitantProstitutiebedrijf aanbodProstituee : Bool) :
    Bool :=
  afnameSeksueleDienst && (aanbodExploitantProstitutiebedrijf || aanbodProstituee)

@[artikel "3:2"]
def art3_2_prostitutie (beschikbaarVoorSeksueleHandelingenMetAnder tegenBetaling : Bool) : Bool :=
  beschikbaarVoorSeksueleHandelingenMetAnder && tegenBetaling

@[artikel "3:2"]
def art3_2_prostituee := art3_2_prostitutie

@[artikel "3:2"]
def art3_2_seksinrichting (a : Activiteit)
    (publiekToegankelijk beslotenRuimte onderdeelVanBedrijf : Bool) : Bool :=
  publiekToegankelijk && beslotenRuimte && onderdeelVanBedrijf && decide (art3_2_seksbedrijf a)

/-- Een ruimte met de feiten waaraan 3:2 "seksinrichting" toetst, en het bedrijf waartoe zij hoort. -/
structure Ruimte where
  activiteit : Activiteit
  publiekToegankelijk : Bool
  besloten : Bool
  onderdeelVanBedrijf : Bool
  deriving DecidableEq, Repr

def Ruimte.seksinrichting (r : Ruimte) : Bool :=
  art3_2_seksinrichting r.activiteit r.publiekToegankelijk r.besloten r.onderdeelVanBedrijf

/-- Wat iemand bij een seksbedrijf doet, met de feiten waaraan de persoonsbegrippen van 3:2 toetsen.
Zonder feiten is iemand geen exploitant, beheerder of prostituee. -/
structure Betrokkene where
  natuurlijkPersoon : Bool := true
  /-- exploitant: het bedrijf wordt voor diens rekening en risico uitgeoefend -/
  voorEigenRekeningEnRisico : Bool := false
  bestuurder : Bool := false
  bevoegdeVertegenwoordiger : Bool := false
  voorRekeningEnRisicoRechtspersoon : Bool := false
  aangesteldDoorExploitant : Bool := false
  feitelijkeLeiding : Bool := false
  beschikbaarVoorSeksueleHandelingen : Bool := false
  tegenBetaling : Bool := false
  /-- bezoeker: aanwezigheid "wegens dringende redenen noodzakelijk" (open norm) -/
  dringendNoodzakelijk : Bool := false
  deriving DecidableEq, Repr

def Betrokkene.exploitant (b : Betrokkene) (a : Activiteit) : Bool :=
  art3_2_exploitant a b.voorEigenRekeningEnRisico b.bestuurder b.bevoegdeVertegenwoordiger
    b.voorRekeningEnRisicoRechtspersoon

def Betrokkene.beheerder (b : Betrokkene) (a : Activiteit) : Bool :=
  art3_2_beheerder a b.natuurlijkPersoon b.aangesteldDoorExploitant b.feitelijkeLeiding

def Betrokkene.prostituee (b : Betrokkene) : Bool :=
  art3_2_prostituee b.beschikbaarVoorSeksueleHandelingen b.tegenBetaling

/-- Een bestuurder is exploitant als het bedrijf voor rekening van de rechtspersoon loopt. Wie zelf
feitelijk leiding geeft zonder door de exploitant te zijn aangesteld, is geen beheerder. -/
example :
    let b : Betrokkene := { bestuurder := true, voorRekeningEnRisicoRechtspersoon := true }
    b.exploitant voorbeeldVertoning = true ∧
    { b with voorRekeningEnRisicoRechtspersoon := false }.exploitant voorbeeldVertoning = false ∧
    Betrokkene.beheerder { feitelijkeLeiding := true } voorbeeldVertoning = false := by decide

/-- APV 3:2 "bevoegd bestuursorgaan: het college of, voor zover het betreft voor het publiek
openstaande gebouwen en daarbij behorende erven als bedoeld in artikel 174 van de Gemeentewet,
de burgemeester". Het gebouw of erf wordt gekwalificeerd met art. 174 lid 1 Gemeentewet. -/
@[artikel "3:2"]
def art3_2_bevoegdBestuursorgaan (o : Wetgeving.Gemeentewet.Art174_Object) : Bestuursorgaan :=
  if Wetgeving.Gemeentewet.art174_lid1_publiekGebouwOfErf o then .burgemeester else .college

/-- Het bevoegd bestuursorgaan is nooit de gemeenteraad. -/
theorem art3_2_bevoegd_nooit_raad (o : Wetgeving.Gemeentewet.Art174_Object) :
    art3_2_bevoegdBestuursorgaan o ≠ .gemeenteraad := by
  unfold art3_2_bevoegdBestuursorgaan; split <;> decide

/-- APV 3:2 volgt art. 174 lid 3 Gemeentewet voor publieke gebouwen en erven. -/
theorem art3_2_volgt_art174 (o : Wetgeving.Gemeentewet.Art174_Object)
    (h : Wetgeving.Gemeentewet.art174_lid1_publiekGebouwOfErf o = true) :
    (Wetgeving.Gemeentewet.art174_lid3_uitvoerder o).map Bestuursorgaan.vanGemeentewet =
      some (art3_2_bevoegdBestuursorgaan o) := by
  simp [Wetgeving.Gemeentewet.art174_lid3_publiekGebouwOfErf o h, art3_2_bevoegdBestuursorgaan,
    h, Bestuursorgaan.vanGemeentewet]

/-- APV 3:2 volgt de hele verdeling van de Gemeentewet (art. 160 lid 1 onder b en art. 174
lid 3), zolang het niet om een openbare samenkomst of vermakelijkheid gaat. -/
theorem art3_2_volgt_art160 (o : Wetgeving.Gemeentewet.Art174_Object)
    (hs : o.openbareSamenkomst = false) (hv : o.openbareVermakelijkheid = false) :
    art3_2_bevoegdBestuursorgaan o =
      Bestuursorgaan.vanGemeentewet (Wetgeving.Gemeentewet.art160_verordeningUitvoerder o) := by
  unfold art3_2_bevoegdBestuursorgaan Wetgeving.Gemeentewet.art160_verordeningUitvoerder
    Wetgeving.Gemeentewet.art174_lid3_uitvoerder Wetgeving.Gemeentewet.art174_lid1_onderToezicht
  cases h : Wetgeving.Gemeentewet.art174_lid1_publiekGebouwOfErf o <;>
    simp [hs, hv, Wetgeving.Gemeentewet.art160_lid1_b_uitvoerder, Bestuursorgaan.vanGemeentewet]

/-- APV 3:2 beperkt de burgemeester uitdrukkelijk tot gebouwen en erven. Bij een openbare
vermakelijkheid buiten een publiek gebouw wijst 3:2 het college aan, terwijl art. 174 lid 3
Gemeentewet de uitvoering van de verordening bij de burgemeester legt. -/
example : art3_2_bevoegdBestuursorgaan { openbareVermakelijkheid := true } = .college ∧
    Wetgeving.Gemeentewet.art160_verordeningUitvoerder { openbareVermakelijkheid := true } =
      .burgemeester := by decide

/-! ## APV 3:2a Nadere regels -/

/-- APV 3:2a: "kan het college … nadere regels vaststellen". -/
@[artikel "3:2a"]
def art3_2a_bevoegd : Bestuursorgaan := .college

@[artikel "3:2a"]
def art3_2a_magNadereRegelsVaststellen (orgaan : Bestuursorgaan)
    (overBevoegdheidHoofdstuk3 metOogOpBelangenHoofdstuk3 : Bool) : Prop :=
  orgaan = art3_2a_bevoegd ∧ overBevoegdheidHoofdstuk3 = true ∧ metOogOpBelangenHoofdstuk3 = true

/-- Let op: 3:2a laat het **college** nadere regels stellen over de uitoefening van "de
bevoegdheden zoals genoemd in dit hoofdstuk", ook als die bevoegdheden bij de burgemeester
liggen (3:2 bevoegd bestuursorgaan, 3:22). -/
theorem art3_2a_college_ook_over_burgemeestersbevoegdheid :
    art3_2a_bevoegd ≠ art3_2_bevoegdBestuursorgaan { voorPubliekOpenstaandGebouw := true } := by
  decide

end Wetgeving.APVNissewaard2020.H3
