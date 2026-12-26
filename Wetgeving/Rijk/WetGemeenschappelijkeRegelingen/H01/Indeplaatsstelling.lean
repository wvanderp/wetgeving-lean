import Wetgeving.Rijk.Bekendmakingswet.H01.Bekendmaking
import Wetgeving.Rijk.Gemeentewet.H08.Indeplaatsstelling
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Bevoegdheden

/-!
# Wet gemeenschappelijke regelingen, art. 32a–32j, 45a, 45b en 50da: als een samenwerkingsverband zijn werk niet doet

Bron: BWBR0003740, toestand van 12 februari 2025.
<https://wetten.overheid.nl/BWBR0003740/2025-02-12>

Art. 32b–32j volgen art. 124–124h Gemeentewet bijna woord voor woord; hier wordt met die regels gerekend. Provincies (art. 45a) en waterschappen (art. 50da) hebben een eigen ingrijper. Welk van de drie
geldt in een mengvorm (art. 56a, 65a, 78a en 88a), zegt `Hoofdstuk.regime`.
-/

namespace Wetgeving.WetGemeenschappelijkeRegelingen

open Gemeentewet (Toezichthouder Art124a_Verzoek)

/-! ## Binnen het openbaar lichaam (art. 32a en 50da lid 1) -/

/-- Art. 32a: laat een bestuurscommissie een beslissing liggen die een andere wet van haar vraagt, dan voorziet het bestuur dat haar de bevoegdheid gaf. -/
@[artikel "32a", artikel "45a" 1]
def voorzietVoorCommissie (bevoegdheidVan : Bestuur) (andereWet nietOfNietNaarBehoren : Bool) : Option Bestuur :=
  if andereWet && nietOfNietNaarBehoren && (bevoegdheidVan == .algemeen || bevoegdheidVan == .dagelijks) then some bevoegdheidVan else none

/-- Wie de bevoegdheid gaf, lost het op; bij besluiten op grond van deze wet zelf niemand. -/
theorem commissie_verzuim : [Bestuur.algemeen, .dagelijks, .voorzitter].map (voorzietVoorCommissie · true true) = [some .algemeen, some .dagelijks, none] ∧ voorzietVoorCommissie .algemeen false true = none ∧
    voorzietVoorCommissie .algemeen true false = none := by decide

/-- Art. 50da lid 1 en 2: wie bij waterschappen voorziet als dit bestuur een gevorderde beslissing niet neemt: voor het algemeen bestuur het dagelijks bestuur, voor de andere besturen gedeputeerde staten
(`none`). -/
@[artikel "50da" 1, artikel "50da" 2]
def voorzietBijWaterschappen (verzuimer : Bestuur) : Option Bestuur := if verzuimer == .algemeen then some .dagelijks else none

/-- **Bij waterschappen neemt het dagelijks bestuur de beslissing van het algemeen bestuur over**, dat het zelf heeft gekozen. Bij gemeenten en provincies gaat het meteen naar de toezichthouder. -/
theorem waterschappen_eerstZelf : voorzietBijWaterschappen .algemeen = some .dagelijks ∧ voorzietBijWaterschappen .dagelijks = none ∧ voorzietBijWaterschappen .vanOrganisatie = none ∧
    voorzietBijWaterschappen .gemeenschappelijkOrgaan = none ∧ voorzietBijWaterschappen .voorzitter = none := by decide

/-! ## Wie van buiten ingrijpt (art. 32b lid 1, 32c, 32d, 45a en 50da lid 2) -/

/-- Art. 32b lid 1, 32c lid 1, 32d lid 1, 45a lid 1 en 50da lid 2: wie op dag `d` in de plaats van het bestuur kan treden. Bij gemeenten gedeputeerde staten, of de minister voor een wet uit de bijlage bij de
Gemeentewet of na een vruchteloos verzoek; bij provincies altijd de minister; bij waterschappen altijd gedeputeerde staten. -/
@[artikel "32b" 1, artikel "32c" 1, artikel "32d" 1, artikel "45a" 1, artikel "50da" 2, artikel "56a" 1, artikel "56a" 2, artikel "65a" 1, artikel "65a" 2, artikel "78a" 1, artikel "78a" 2, artikel "78a" 3,
  artikel "88a" 1, artikel "88a" 2]
def ingrijper (h : Hoofdstuk) (o : Overdragers) (inBijlage : Bool) (verzoek : Option Art124a_Verzoek) (d : Dag) : Option Toezichthouder :=
  match h.regime o with
  | some .gemeenten => some (Gemeentewet.bevoegdOp inBijlage .college verzoek d)
  | some .provincies => some .minister
  | some .waterschappen => some .gedeputeerdeStaten
  | _ => none

/-- **Voor de Jeugdwet grijpt de minister in, voor een gewone wet de provincie.** De commissaris van de Koning komt er niet aan te pas, ook niet als burgemeesters samenwerken, anders dan bij een enkele
gemeente (art. 124 lid 1 Gemeentewet). -/
theorem ingrijper_gemeenten (o : Overdragers) (d : Dag) : ingrijper .gemeenten o (!(Gemeentewet.bevoegdeMinisteries "Jeugdwet").isEmpty) none d = some .minister ∧
    ingrijper .gemeenten o (!(Gemeentewet.bevoegdeMinisteries "Omgevingswet").isEmpty) none d = some .gedeputeerdeStaten ∧ Gemeentewet.toezichthouder false .burgemeester = .commissarisVanDeKoning := by
  have h1 : (!(Gemeentewet.bevoegdeMinisteries "Jeugdwet").isEmpty) = true := by decide +kernel
  have h2 : (!(Gemeentewet.bevoegdeMinisteries "Omgevingswet").isEmpty) = false := by decide +kernel
  rw [h1, h2]; exact ⟨rfl, rfl, rfl⟩

/-- Na een verzoek dat de provincie naast zich neerlegt, gaat de bevoegdheid over op de minister. Bij provincies is het altijd de minister, bij waterschappen altijd de provincie, en in het gat van hoofdstuk VI
niemand. -/
theorem ingrijper_overig (b : Bool) (v : Option Art124a_Verzoek) (o : Overdragers) (d : Dag) : ingrijper .provincies o b v d = some .minister ∧ ingrijper .waterschappen o b v d = some .gedeputeerdeStaten ∧
    ingrijper .alleDrie ⟨true, false, true⟩ b v d = none ∧ ingrijper .gemeenten o false (some ⟨true, true, 10, none⟩) 11 = some .minister ∧ ingrijper .gemeenten o false (some ⟨true, true, 10, none⟩) 10 = some .gedeputeerdeStaten :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Een verzuim van het bestuur van een samenwerkingsverband (art. 32b lid 1). -/
@[artikel "32b" 1, artikel "50da" 2]
structure Verzuim where
  /-- De bevoegdheid is door de deelnemers overgedragen. -/
  overgedragen : Bool
  /-- Zij berust op een andere wet dan de Gemeentewet (bij provincies: dan de Provinciewet, art. 45a lid 1 onder b). -/
  andereWet : Bool
  /-- Een gevorderde beslissing, handeling of resultaat blijft uit of is niet naar behoren. -/
  inGebreke : Bool
  deriving DecidableEq, Repr

/-- Art. 32b lid 1–3, 32f en 50da lid 3: kan op dag `d` worden ingegrepen? Met de termijn, de spoed, het alsnog voorzien en de intrekking van art. 124 Gemeentewet. Bij waterschappen maakt de tekst geen verschil
tussen wetten. -/
@[artikel "32b" 1, artikel "32b" 2, artikel "32b" 3, artikel "32f", artikel "45a" 1, artikel "50da" 2, artikel "50da" 3]
def Verzuim.magIngrijpen (z : Verzuim) (regime : Hoofdstuk) (i : Gemeentewet.Indeplaatsstelling) (d : Dag) : Bool :=
  z.overgedragen && { i with verwaarlozing := ⟨if z.andereWet || regime == Hoofdstuk.waterschappen then .medebewind else .autonomie, z.inGebreke⟩ }.magUitvoeren d

/-- Een besluit tot indeplaatsstelling met tien dagen om het zelf op te lossen. -/
def voorbeeldbesluit : Gemeentewet.Indeplaatsstelling := { verwaarlozing := ⟨.medebewind, true⟩, termijn := 10 }

/-- Elke eis telt. **Zonder spoed krijgt het bestuur eerst een termijn, en alsnog doen wat moet voorkomt het ingrijpen.** Bij waterschappen kan het ook bij taken uit de Waterschapswet zelf. -/
theorem ingrijpen_elkeEis (o a g : Bool) : (Verzuim.mk o a g).magIngrijpen .gemeenten voorbeeldbesluit 11 = (o && a && g) ∧ (Verzuim.mk true true true).magIngrijpen .gemeenten voorbeeldbesluit 10 = false ∧
    (Verzuim.mk true true true).magIngrijpen .gemeenten { voorbeeldbesluit with spoed := true } 1 = true ∧ (Verzuim.mk true true true).magIngrijpen .gemeenten { voorbeeldbesluit with alsnogVoorzien := some 9 } 11 = false ∧
    (Verzuim.mk true true true).magIngrijpen .gemeenten { voorbeeldbesluit with ingetrokken := some 9 } 11 = false ∧ (Verzuim.mk true false true).magIngrijpen .waterschappen voorbeeldbesluit 11 = true := by
  cases o <;> cases a <;> cases g <;> decide

/-- Art. 45a lid 2: gaan samenhangende zaken meer ministers aan, dan kunnen zij hun bevoegdheid aan één van hen overdragen. -/
@[artikel "45a" 2]
def eenMinisterVoorAllen (aantalMinisters : Nat) (zelfdeLichaam samenhang : Bool) : Bool := decide (1 < aantalMinisters) && zelfdeLichaam && samenhang

/-- Elke eis telt: meer ministers, hetzelfde samenwerkingsverband en samenhang. -/
theorem eenMinister (a b : Bool) : eenMinisterVoorAllen 2 a b = (a && b) ∧ eenMinisterVoorAllen 1 true true = false := by simp [eenMinisterVoorAllen]

/-! ## Mededeling, kosten en uitvoering (art. 32b lid 4 en 32d–32i) -/

/-- Art. 32b lid 4: het blad voor het besluit en het voornemen: "het publicatieblad, bedoeld in artikel 2, vijfde lid, van de Bekendmakingswet", dus dat van het samenwerkingsverband. -/
@[artikel "32b" 4, artikel "32c" 2]
def bladIndeplaatsstelling : Option Bekendmakingswet.Blad := Bekendmakingswet.art2_blad .gemeenschappelijkeRegeling

/-- Art. 32b lid 4, 32c lid 2 en 32d lid 2: is het besluit goed meegedeeld? In het blad, aan het bestuur en aan de raden, zowel het voornemen als het besluit. Bij een wet uit de bijlage licht de minister vooraf
gedeputeerde staten in. -/
@[artikel "32b" 4, artikel "32c" 2, artikel "32d" 2]
def ingrijpenMeegedeeld (door : Toezichthouder) (inBijlage inBlad aanBestuur aanRaden provincieVooraf : Bool) : Bool :=
  inBlad && aanBestuur && aanRaden && (!(inBijlage && door == .minister) || provincieVooraf)

/-- **Het bericht staat in het blad van wie zijn werk niet deed.** Bij een gemeente staat het juist in het blad van wie ingrijpt. -/
theorem ingrijpen_blad : bladIndeplaatsstelling = some .publicatieblad ∧ Gemeentewet.Toezichthouder.gedeputeerdeStaten.blad = .provinciaalBlad ∧ Gemeentewet.Toezichthouder.minister.blad = .staatscourant := ⟨rfl, rfl, rfl⟩

/-- Elke mededeling telt; de provincie vooraf inlichten hoeft alleen bij een wet uit de bijlage. -/
theorem ingrijpen_meegedeeld (a b c e : Bool) : ingrijpenMeegedeeld .minister true a b c e = (a && b && c && e) ∧ ingrijpenMeegedeeld .minister false a b c false = (a && b && c) ∧
    ingrijpenMeegedeeld .gedeputeerdeStaten false a b c false = (a && b && c) := by cases a <;> cases b <;> cases c <;> cases e <;> decide

/-- Wie de kosten draagt (art. 32b lid 1, 32e lid 2 en 50da lid 2). -/
@[artikel "32b" 1, artikel "32e" 2, artikel "50da" 2]
inductive Betaler where
  | samenwerkingsverband | deelnemers
  deriving DecidableEq, Repr

@[inherit_doc Betaler, artikel "32b" 1, artikel "32e" 2, artikel "50da" 2]
def Vorm.betaler (v : Vorm) : Betaler := if v.rechtspersoon then .samenwerkingsverband else .deelnemers

/-- Art. 32e lid 2: wat ten laste komt, na wat op derden kan worden verhaald. -/
@[artikel "32e" 2]
def kostenIngrijpen (kosten verhaalbaar : Nat) : Nat := Gemeentewet.art124c_lastenGemeente kosten verhaalbaar

/-- **Een gemeenschappelijk orgaan heeft geen eigen geld, dus betalen de deelnemers.** Wat een overtreder moet vergoeden, gaat er eerst af. -/
theorem kosten_wie : [Vorm.openbaarLichaam, .bedrijfsvoeringsorganisatie, .gemeenschappelijkOrgaan].map (·.betaler) = [.samenwerkingsverband, .samenwerkingsverband, .deelnemers] ∧ kostenIngrijpen 1000 300 = 700 := by decide

/-- Art. 32e lid 1: bij de uitvoering heeft de ingrijper de bevoegdheden die het bestuur bij of krachtens de wet, of bij de regeling, had. -/
@[artikel "32e" 1]
def bevoegdhedenIngrijper {B : Type} (bijWet bijRegeling : B → Bool) (b : B) : Bool := Gemeentewet.art124c_bevoegdheden (fun b => bijWet b || bijRegeling b) b

/-- Ook wat alleen de regeling gaf, kan de ingrijper gebruiken; meer niet. -/
theorem bevoegdheden_ingrijper {B : Type} (w r : B → Bool) (b : B) : bevoegdhedenIngrijper w r b = true ↔ w b = true ∨ r b = true := by simp [bevoegdhedenIngrijper, Gemeentewet.art124c_bevoegdheden]

/-- Art. 32f: intrekken kan als het bestuur aannemelijk maakt dat het "zonder voorbehoud" alsnog voorziet. -/
@[artikel "32f"]
def magIntrekken (aannemelijk zonderVoorbehoud : Bool) : Bool := Gemeentewet.art124d_magIntrekken aannemelijk zonderVoorbehoud

/-- Een belofte met een "mits" is niet genoeg. -/
theorem intrekken (a z : Bool) : magIntrekken a z = (a && z) := rfl

/-- Art. 32g en 32i lid 2 met art. 5:15–5:17 Awb: wat ambtenaren kunnen die de provincie of de minister aanwijst om toe te zien of om het besluit uit te voeren. Alleen bij taken uit een andere wet dan de
Gemeentewet. -/
@[artikel "32g", artikel "32i" 2]
def ambtenaarBevoegd (aangewezen andereWet nodig : Bool) (b : Awb.Toezichtbevoegdheid) : Bool := andereWet && Gemeentewet.toezichtambtenaarBevoegd aangewezen nodig b

/-- **De toezichthouder mag het kantoor in en de boeken inzien, maar geen kasten of auto's doorzoeken.** -/
theorem ambtenaar_grenzen (a w n : Bool) : [Awb.Toezichtbevoegdheid.plaatsBetreden, .inlichtingenVorderen, .zakelijkeGegevensInzien].map (ambtenaarBevoegd a w n) = [w && (a && n), w && (a && n), w && (a && n)] ∧
    [Awb.Toezichtbevoegdheid.zakenOnderzoeken, .vervoermiddelOnderzoeken].map (ambtenaarBevoegd true true true) = [false, false] := by cases a <;> cases w <;> cases n <;> decide

/-- Art. 32h lid 1 en 2: bezwaar en beroep lopen via wie het besluit namens het bestuur nam. -/
@[artikel "32h" 1, artikel "32h" 2]
def rechtsgangIngrijpen (t : Toezichthouder) : Gemeentewet.Rechtsgang := t.rechtsgang

/-- Art. 32h lid 3: het bestuur zelf kan tegen het besluit dat namens hem is genomen niet in beroep. -/
@[artikel "32h" 3]
def beroepDoorBestuur (tegenBesluitNamensBestuur : Bool) : Bool := Gemeentewet.art124f_lid3_beroepGemeentebestuur tegenBesluitNamensBestuur

/-- **Wie bezwaar maakt, komt bij de ingrijper terecht.** Het bestuur kan alleen de ingreep zelf aanvechten, niet wat er namens hem is besloten. -/
theorem rechtsgang_ingrijpen (t : Toezichthouder) : rechtsgangIngrijpen t = ⟨t, t⟩ ∧ beroepDoorBestuur true = false ∧ beroepDoorBestuur false = true := ⟨rfl, rfl, rfl⟩

/-- Art. 32i lid 1 en 2 en 45a lid 1: wat de ingrijper kan verlangen. Ambtenaren en informatie "op eerste vordering" noemt lid 1 alleen bij gedeputeerde staten; bij provincies leest art. 45a daar "Onze
Minister". Voor waterschappen is er geen zo'n plicht: art. 50da noemt art. 32i niet. -/
@[artikel "32i" 1, artikel "32i" 2, artikel "45a" 1]
def kanVerlangen (regime : Hoofdstuk) (t : Toezichthouder) (m : Gemeentewet.Medewerking) : Bool :=
  match regime with
  | .gemeenten => t.kanVerlangen m
  | .provincies => true
  | _ => false

/-- Art. 32i lid 1: wie de ambtenaren levert: het samenwerkingsverband, of bij een gemeenschappelijk orgaan de deelnemers. -/
@[artikel "32i" 1]
def Vorm.levertAmbtenaren (v : Vorm) : Betaler := v.betaler

/-- **Bij gemeenten kan de minister geen ambtenaren opeisen, bij provincies wel**, en gedeputeerde staten kunnen het bij gemeenten ook. Waterschappen hoeven niets te leveren. -/
theorem verlangen_verschil (m : Gemeentewet.Medewerking) (t : Toezichthouder) : kanVerlangen .gemeenten .minister .ambtenarenLeveren = false ∧ kanVerlangen .gemeenten .gedeputeerdeStaten m = true ∧
    kanVerlangen .gemeenten .minister .aanwijzingOpvolgen = true ∧ kanVerlangen .provincies .minister m = true ∧ kanVerlangen .waterschappen t m = false ∧
    Vorm.gemeenschappelijkOrgaan.levertAmbtenaren = .deelnemers ∧ Vorm.openbaarLichaam.levertAmbtenaren = .samenwerkingsverband := by cases m <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Informatie over de uitvoering (art. 32j en 45b) -/

/-- Een regel over systematische informatie (art. 32j en 45b). -/
@[artikel "32j", artikel "45b"]
inductive Informatieregel where
  /-- Een algemene maatregel van bestuur; `opVoordrachtBZK`: op voordracht van de minister van BZK. -/
  | amvb (opVoordrachtBZK : Bool)
  | ministerieel
  | provincialeVerordening
  deriving DecidableEq, Repr

/-- Art. 32j en 45b: kan deze regel er zijn? De nadere regels kunnen bij gemeenten ook in een provinciale verordening staan, bij provincies niet. -/
@[artikel "32j", artikel "45b"]
def Informatieregel.mag (r : Informatieregel) (regime : Hoofdstuk) : Bool :=
  match r with
  | .amvb bzk => bzk && (regime == .gemeenten || regime == .provincies)
  | .ministerieel => regime == .gemeenten || regime == .provincies
  | .provincialeVerordening => regime == .gemeenten

/-- Art. 32j en 45b: aan wie de informatie gaat: het provinciebestuur, of de minister bij een wet uit de bijlage en bij provincies. -/
@[artikel "32j", artikel "45b"]
def informatieNaar (regime : Hoofdstuk) (inBijlage : Bool) : Toezichthouder := if regime == .provincies then .minister else Gemeentewet.art124h_ontvanger inBijlage

/-- De informatie gaat naar wie kan ingrijpen. Voor waterschappen is er geen grondslag. -/
theorem informatie_verdeling (o : Overdragers) (b : Bool) (d : Dag) : ingrijper .gemeenten o b none d = some (informatieNaar .gemeenten b) ∧ ingrijper .provincies o b none d = some (informatieNaar .provincies b) ∧
    [Hoofdstuk.gemeenten, .provincies, .waterschappen].map (Informatieregel.provincialeVerordening.mag ·) = [true, false, false] ∧ [Hoofdstuk.gemeenten, .provincies, .waterschappen].map ((Informatieregel.amvb true).mag ·) = [true, true, false] ∧
    [Hoofdstuk.gemeenten, .provincies, .waterschappen].map (Informatieregel.ministerieel.mag ·) = [true, true, false] ∧ (Informatieregel.amvb false).mag .gemeenten = false := by cases b <;> exact ⟨rfl, rfl, by decide, by decide, by decide, by decide⟩

end Wetgeving.WetGemeenschappelijkeRegelingen
