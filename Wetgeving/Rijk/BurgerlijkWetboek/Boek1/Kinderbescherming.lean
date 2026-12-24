import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.OuderlijkGezag

/-!
# Burgerlijk Wetboek Boek 1, titel 14: ondertoezichtstelling en beëindiging van gezag (art. 1:254–1:278)

Bron: BWBR0002656, toestand 1 januari 2024 (`BWBR0002656_2024-01-01_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0002656/2024-02-09>

De gronden voor beëindiging van gezag (art. 1:266) staan in `CurateleEnGezag.lean`. `Kinderrechtbesluit.magVerzoeken` zet voor alle beslissingen naast
elkaar wie ze mag vragen. Dat een kind "ernstig in zijn ontwikkeling wordt bedreigd" en wat een "aanvaardbare termijn" is, beoordeelt de rechter.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Gronden (art. 1:254–1:257 en 1:266–1:269) -/

/-- De feiten voor een ondertoezichtstelling. Art. 1:254: "gecertificeerde instelling" is die van art. 1.1 Jeugdwet. -/
@[artikel "1:254", artikel "1:255" 1]
structure Toezichtsfeiten where
  ernstigBedreigd : Bool
  /-- Onder a: de nodige zorg wordt niet of onvoldoende geaccepteerd. -/
  zorgNietGeaccepteerd : Bool
  /-- Onder b: naar verwachting kunnen de ouders binnen een aanvaardbare termijn zelf de verantwoordelijkheid dragen. -/
  oudersBinnenTermijnInStaat : Bool
  deriving DecidableEq, Repr

/-- Art. 1:255 lid 1: de grond voor ondertoezichtstelling (ook voor verlenging, art. 1:260, en opheffing, art. 1:261). -/
@[artikel "1:255" 1, artikel "1:260" 1, artikel "1:261" 1]
def Toezichtsfeiten.grond (f : Toezichtsfeiten) : Bool := f.ernstigBedreigd && f.zorgNietGeaccepteerd && f.oudersBinnenTermijnInStaat

/-- Dezelfde feiten als grond voor beëindiging van het gezag. -/
def Toezichtsfeiten.voorBeeindiging (f : Toezichtsfeiten) (gezagMisbruikt : Bool) : Beeindigingsfeiten :=
  { ernstigBedreigd := f.ernstigBedreigd, nietInStaatBinnenTermijn := !f.oudersBinnenTermijnInStaat, gezagMisbruikt := gezagMisbruikt }

/-- **Ondertoezichtstelling en beëindiging van het gezag sluiten elkaar uit**, misbruik daargelaten: het verschil zit in de verwachting of de ouders het binnen een aanvaardbare termijn weer zelf kunnen. -/
theorem art1_255_266_uitsluitend (f : Toezichtsfeiten) : (f.grond && art1_266_327_kanBeeindigen .ouderlijkGezag (f.voorBeeindiging false)) = false := by
  obtain ⟨a, b, c⟩ := f; cases a <;> cases b <;> cases c <;> rfl

/-- **Ouders die alle hulp aanvaarden, houden de kinderrechter buiten de deur zolang er uitzicht is**: zonder geweigerde zorg geen ondertoezichtstelling, hoe ernstig de bedreiging ook is. Is er geen uitzicht, dan kan het gezag wel worden
beëindigd, ook van ouders die meewerken. -/
theorem art1_255_meewerken (uitzicht : Bool) :
    (⟨true, false, uitzicht⟩ : Toezichtsfeiten).grond = false ∧
      art1_266_327_kanBeeindigen .ouderlijkGezag ((⟨true, false, uitzicht⟩ : Toezichtsfeiten).voorBeeindiging false) = !uitzicht := by cases uitzicht <;> decide

/-- Art. 1:255 lid 4: de beschikking noemt de concrete bedreigingen en een daarop afgestemde duur. Art. 1:262 lid 1 verwijst daarnaar als "artikel 255, vijfde lid"; lid 5 gaat over broers en zussen, bedoeld is lid 4. -/
@[artikel "1:255" 4, artikel "1:262" 1]
structure Toezichtsbeschikking where
  bedreigingen : List String
  ingang : Dag
  /-- De door de rechter bepaalde duur, als einddatum. -/
  tot : Dag
  deriving DecidableEq, Repr

/-- Art. 1:258: hoogstens een jaar, los van de voorlopige ondertoezichtstelling. -/
@[artikel "1:255" 4, artikel "1:258"]
def Toezichtsbeschikking.geldig (b : Toezichtsbeschikking) : Bool := !b.bedreigingen.isEmpty && decide (b.tot ≤ Kalender.jarenLater b.ingang 1)

/-- Art. 1:255 lid 5: de kinderrechter kan andere kinderen in het gezin meenemen, op verzoek van de raad of ambtshalve, als de grond ook voor hen geldt. -/
@[artikel "1:255" 5]
def art1_255_lid5_aanvullen (f : Toezichtsfeiten) (verzoekRaadOfAmbtshalve : Bool) : Bool := f.grond && verzoekRaadOfAmbtshalve

/-- Art. 1:257: voorlopig bij een ernstig vermoeden van de grond en een acute en ernstige bedreiging, voor hoogstens drie maanden; herroeping kan altijd. -/
@[artikel "1:257" 1, artikel "1:257" 2]
def art1_257_voorlopig (ernstigVermoeden acuutEnErnstig : Bool) (ingang tot : Dag) : Bool := ernstigVermoeden && acuutEnErnstig && decide (tot ≤ Kalender.maandenLater ingang 3)

/-- **Zonder verlenging kan het toezicht samen vijftien maanden duren**, want de voorlopige drie maanden tellen niet mee voor het jaar (art. 1:258). -/
theorem art1_258_vijftienMaanden :
    let v := Datum.nr ⟨2024, 2, 9⟩; let o := Datum.nr ⟨2024, 5, 9⟩; let e := Datum.nr ⟨2025, 5, 9⟩
    art1_257_voorlopig true true v o = true ∧ (⟨["verwaarlozing"], o, e⟩ : Toezichtsbeschikking).geldig = true ∧ Kalender.maandenLater v 15 = e := by decide +kernel

/-- Art. 1:260 lid 1: telkens hoogstens een jaar erbij, zolang de grond er is; een maximum aantal verlengingen is er niet. -/
@[artikel "1:260" 1]
def art1_260_verlengd (f : Toezichtsfeiten) (tot nieuwTot : Dag) : Bool := f.grond && decide (nieuwTot ≤ Kalender.jarenLater tot 1)

/-- Art. 1:255 lid 3: wie na een geweigerd onderzoeksverzoek het oordeel van de kinderrechter kan afdwingen: het college krijgt bericht, de burgemeester vraagt de raad de rechter te laten oordelen, en die moet dat binnen twee weken doen.
Art. 1:267 lid 2 geeft de gecertificeerde instelling hetzelfde voor beëindiging van het gezag. De rechter kan de maatregel dan ambtshalve uitspreken. -/
@[artikel "1:255" 3, artikel "1:267" 2]
def raadVraagtOordeelVoor (dagtekeningVerzoek : Dag) : Option Dag := AlgemeneTermijnenwet.einddag dagtekeningVerzoek (.weken 2)

/-- Art. 1:256: een asielzoekend kind in een opvangcentrum kan onder toezicht komen van een aanvaarde rechtspersoon. Bij vervanging (lid 4) een gecertificeerde instelling met een contract of subsidie van de gemeente van zijn woonplaats. -/
@[artikel "1:256" 1, artikel "1:256" 2, artikel "1:256" 3, artikel "1:256" 4]
structure AanvaardeRechtspersoon where
  aanvaardDoorMinister : Bool
  /-- Lid 2: aanvaard tot deze dag. -/
  tot : Option Dag := none
  voldoetAanVoorwaarden : Bool := true
  deriving DecidableEq, Repr

@[artikel "1:256" 1, artikel "1:256" 2, artikel "1:302" 2, artikel "1:302" 3]
def AanvaardeRechtspersoon.bevoegd (r : AanvaardeRechtspersoon) (op : Dag) : Bool := r.aanvaardDoorMinister && r.voldoetAanVoorwaarden && r.tot.all (fun t => decide (op ≤ t))

@[artikel "1:256" 4]
def art1_256_ambtshalveVervangen (r : AanvaardeRechtspersoon) (op : Dag) (continuiteitNodig : Bool) : Bool := !r.bevoegd op && !continuiteitNodig

vereist Vreemdelingenwet2000 art "28" voor AanvaardeRechtspersoon omdat "art. 1:256 lid 1: de aanvraag van een asielvergunning"
vereist WetCentraalOrgaanOpvangAsielzoekers art "1" voor AanvaardeRechtspersoon omdat "art. 1:256 lid 1: het opvangcentrum"
vereist Jeugdwet art "2.4" lid 1 voor raadVraagtOordeelVoor omdat "art. 1:255 lid 3: het verzoek tot onderzoek van het college"

/-! ## Wie mag wat vragen -/

/-- Betrokkenen bij een kinderbeschermingsmaatregel. -/
inductive Jeugdpartij where
  | gecertificeerdeInstelling
  | raad
  | openbaarMinisterie
  | ouderMetGezag
  | ouderZonderGezag
  /-- Wie, zonder ouder te zijn, het kind als lid van zijn gezin verzorgt en opvoedt; `jaar`: al ten minste een jaar. -/
  | verzorger (jaar : Bool)
  /-- De minderjarige van twaalf jaar of ouder. -/
  | minderjarige
  | omgangsgerechtigde
  | zorgOfJeugdhulpaanbieder
  deriving DecidableEq, Repr

/-- Beslissingen van de kinderrechter en de rechtbank in afdeling 4 en 5. -/
@[artikel "1:255" 2, artikel "1:257" 2, artikel "1:259", artikel "1:260" 2, artikel "1:261" 2, artikel "1:262b", artikel "1:263" 3, artikel "1:264" 1, artikel "1:265b", artikel "1:265c" 2,
  artikel "1:265d" 4, artikel "1:265e" 5, artikel "1:265g", artikel "1:265h", artikel "1:265i", artikel "1:267" 1, artikel "1:268" 4, artikel "1:277" 1, artikel "1:278" 1]
inductive Kinderrechtbesluit where
  /-- Ook voorlopig (art. 1:257). -/
  | ondertoezichtstelling
  | vervangingInstelling
  | verlengingToezicht
  | opheffingToezicht
  | geschilUitvoering
  | bekrachtigingAanwijzing
  | vervallenAanwijzing
  | uithuisplaatsing
  | verlengingUithuisplaatsing
  | intrekkingUithuisplaatsing
  | gedeeltelijkGezag
  | omgangsregeling
  | wijzigingOmgangsregeling
  | medischeBehandeling
  | wijzigingVerblijf
  /-- Ook schorsing (art. 1:268 lid 4). -/
  | beeindigingGezag
  | herstelGezag
  deriving DecidableEq, Repr

/-- Wie een beslissing rechtstreeks kan vragen. -/
@[artikel "1:255" 2, artikel "1:257" 2, artikel "1:259", artikel "1:260" 2, artikel "1:261" 2, artikel "1:262b", artikel "1:263" 3, artikel "1:264" 1, artikel "1:265b" 1, artikel "1:265b" 2,
  artikel "1:265c" 2, artikel "1:265d" 4, artikel "1:265e" 5, artikel "1:265g" 1, artikel "1:265g" 2, artikel "1:265h" 1, artikel "1:265i" 2, artikel "1:267" 1, artikel "1:268" 4, artikel "1:277" 1, artikel "1:278" 1]
def Kinderrechtbesluit.rechtstreeks : Kinderrechtbesluit → Jeugdpartij → Bool
  | .ondertoezichtstelling, p | .beeindigingGezag, p => p == .raad || p == .openbaarMinisterie
  | .vervangingInstelling, p => p == .gecertificeerdeInstelling || p == .raad || p == .ouderMetGezag || p == .minderjarige
  | .geschilUitvoering, p => match p with
    | .ouderMetGezag | .minderjarige | .gecertificeerdeInstelling | .verzorger _ | .zorgOfJeugdhulpaanbieder => true
    | _ => false
  | .vervallenAanwijzing, p => p == .ouderMetGezag || p == .minderjarige
  | .uithuisplaatsing, p => p == .gecertificeerdeInstelling || p == .raad || p == .openbaarMinisterie
  | .intrekkingUithuisplaatsing, p => match p with
    | .ouderMetGezag | .minderjarige | .verzorger _ => true
    | _ => false
  | .wijzigingOmgangsregeling, p => p == .ouderMetGezag || p == .omgangsgerechtigde || p == .minderjarige || p == .gecertificeerdeInstelling
  | .herstelGezag, p => p == .ouderZonderGezag || p == .raad
  | .verlengingToezicht, p | .opheffingToezicht, p | .bekrachtigingAanwijzing, p | .verlengingUithuisplaatsing, p | .gedeeltelijkGezag, p | .omgangsregeling, p | .medischeBehandeling, p
  | .wijzigingVerblijf, p => p == .gecertificeerdeInstelling

/-- Wie een beslissing pas kan vragen als de eerst aangewezene (de raad bij art. 1:255 en 1:267, anders de gecertificeerde instelling) dat niet doet. -/
@[artikel "1:255" 2, artikel "1:260" 2, artikel "1:261" 2, artikel "1:265c" 2, artikel "1:265e" 5, artikel "1:267" 1]
def Kinderrechtbesluit.subsidiair : Kinderrechtbesluit → Jeugdpartij → Bool
  | .ondertoezichtstelling, p => match p with
    | .ouderMetGezag | .ouderZonderGezag | .verzorger _ => true
    | _ => false
  | .beeindigingGezag, p => p == .verzorger true
  | .verlengingToezicht, p => match p with
    | .raad | .ouderMetGezag | .ouderZonderGezag | .verzorger _ | .openbaarMinisterie => true
    | _ => false
  | .opheffingToezicht, p => p == .raad || p == .ouderMetGezag || p == .minderjarige
  | .verlengingUithuisplaatsing, p => p == .raad || p == .openbaarMinisterie
  | .gedeeltelijkGezag, p => match p with
    | .raad | .verzorger _ => true
    | _ => false
  | _, _ => false

/-- Mag deze partij het verzoek doen? -/
def Kinderrechtbesluit.magVerzoeken (b : Kinderrechtbesluit) (p : Jeugdpartij) (eersteDoetHetNiet : Bool) : Bool := b.rechtstreeks p || (eersteDoetHetNiet && b.subsidiair p)

/-- **Een kind van twaalf kan vragen het toezicht te stoppen, niet om het te beginnen of te verlengen.** Het kan de aanwijzing, de uithuisplaatsing en de instelling aanvechten, maar niet om bescherming vragen. -/
theorem art1_255_kindNietZelf (e : Bool) :
    Kinderrechtbesluit.opheffingToezicht.magVerzoeken .minderjarige true = true ∧ Kinderrechtbesluit.ondertoezichtstelling.magVerzoeken .minderjarige e = false ∧
      Kinderrechtbesluit.verlengingToezicht.magVerzoeken .minderjarige e = false := by cases e <;> decide

/-- **Het openbaar ministerie en een ouder zonder gezag kunnen het toezicht laten beginnen en verlengen, maar niet laten opheffen.** -/
theorem art1_261_eenrichting (p : Jeugdpartij) (h : p = .openbaarMinisterie ∨ p = .ouderZonderGezag) :
    Kinderrechtbesluit.ondertoezichtstelling.magVerzoeken p true = true ∧ Kinderrechtbesluit.verlengingToezicht.magVerzoeken p true = true ∧
      Kinderrechtbesluit.opheffingToezicht.magVerzoeken p true = false := by rcases h with rfl | rfl <;> decide

/-- **De instelling die het toezicht uitvoert, kan zelf geen beëindiging van het gezag vragen**; zij kan de raad alleen dwingen het de rechtbank voor te leggen (art. 1:267 lid 2). -/
theorem art1_267_instelling (e : Bool) : Kinderrechtbesluit.beeindigingGezag.magVerzoeken .gecertificeerdeInstelling e = false := by cases e <;> decide

/-! ## Uitvoering van het toezicht (art. 1:262–1:265) -/

/-- Art. 1:262: waar de inspanningen van de instelling op gericht zijn. Art. 1:262a is ingetrokken voordat het in werking trad. -/
@[artikel "1:262" 1, artikel "1:262" 2, artikel "1:262" 3]
inductive Toezichtstaak where
  | hulpBijConcreteBedreigingen
  | oudersZelfLatenDragen
  /-- Lid 2: als de ontwikkeling van het kind daartoe aanleiding geeft. -/
  | zelfstandigheidVergroten
  | gezinsbandBevorderen
  deriving DecidableEq, Repr

/-- Art. 1:262b: geschillen over de uitvoering, behalve over gedragingen waarvoor de klachtregeling van de Jeugdwet geldt. De kinderrechter beproeft eerst een vergelijk. -/
@[artikel "1:262b"]
def art1_262b_ontvankelijk (p : Jeugdpartij) (klachtJeugdwet : Bool) : Bool := Kinderrechtbesluit.geschilUitvoering.magVerzoeken p false && !klachtJeugdwet

/-- Art. 1:263 lid 1 en 2: een schriftelijke aanwijzing als ouder of kind niet instemt of niet genoeg meewerkt, of als dat nodig is om de bedreiging weg te nemen. Zij moeten haar opvolgen. -/
@[artikel "1:263" 1, artikel "1:263" 2]
def art1_263_magAanwijzen (stemtNietInOfWerktNietMee nodigTegenBedreiging : Bool) : Bool := stemtNietInOfWerktNietMee || nodigTegenBedreiging

/-- Art. 1:263 lid 3: bij de bekrachtiging kan een dwangmiddel worden gevraagd, tenzij het belang van het kind zich verzet. -/
@[artikel "1:263" 3]
def art1_263_dwangmiddel (bekrachtigingVerzocht belangVerzet : Bool) : Bool := bekrachtigingVerzocht && !belangVerzet

/-- Art. 1:264 lid 2–4 en 1:265 lid 3 en 4: is het verzoek aan de kinderrechter ontvankelijk? De beslissing gaat erbij; twee weken vanaf de dag na verzending. Beslist de instelling niet op een verzoek om intrekking (`beslist := none`), dan loopt de termijn door. -/
@[artikel "1:264" 1, artikel "1:264" 2, artikel "1:264" 3, artikel "1:264" 4, artikel "1:265" 3, artikel "1:265" 4, artikel "1:265d" 4, artikel "1:265f" 2]
def art1_264_ontvankelijk (beslist : Option Dag) (verzoek : Dag) (verzuimVerschoonbaar : Bool := false) : Bool := match beslist with
  | none => true
  | some d => verzuimVerschoonbaar || (AlgemeneTermijnenwet.einddag d (.weken 2)).any fun e => decide (verzoek ≤ e)

/-- Een verzoek tegen een aanwijzing van vrijdag 26 januari 2024 kan tot en met de peildatum, een dag later niet meer. -/
theorem art1_264_voorbeeld : art1_264_ontvankelijk (some (Datum.nr ⟨2024, 1, 26⟩)) (Datum.nr ⟨2024, 2, 9⟩) = true ∧
    art1_264_ontvankelijk (some (Datum.nr ⟨2024, 1, 26⟩)) (Datum.nr ⟨2024, 2, 10⟩) = false := by decide +kernel

/-- Art. 1:264 lid 1: het verzoek schorst niet, tenzij de kinderrechter anders bepaalt. -/
@[artikel "1:264" 1]
def art1_264_geschorst (kinderrechterBepaaltAnders : Bool) : Bool := kinderrechterBepaaltAnders

/-- Art. 1:265 lid 1, 2 en 4 en 1:265d lid 3: op een verzoek wegens gewijzigde omstandigheden beslist de instelling schriftelijk binnen twee weken; blijft dat uit, dan geldt het als afgewezen. -/
@[artikel "1:265" 1, artikel "1:265" 2, artikel "1:265" 4, artikel "1:265d" 2, artikel "1:265d" 3]
def art1_265_geldtAlsAfgewezen (ontvangen op : Dag) (beslist : Option Dag) : Bool :=
  (AlgemeneTermijnenwet.einddag ontvangen (.weken 2)).any (fun e => decide (e < op)) && !beslist.any (fun b => decide (b ≤ op))

/-! ## Uithuisplaatsing (art. 1:265a–1:265k) -/

/-- Een machtiging tot uithuisplaatsing. -/
@[artikel "1:265a", artikel "1:265b" 1, artikel "1:265c" 1, artikel "1:265c" 3]
structure Uithuisplaatsing where
  machtiging : Dag
  tot : Dag
  uitgevoerd : Option Dag := none
  /-- Art. 1:265b lid 3: een machtiging voor gesloten jeugdhulp (art. 6.1.2 of 6.1.3 Jeugdwet), die ook als machtiging geldt. -/
  geslotenJeugdhulp : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:265b lid 1: de grond: noodzakelijk voor de verzorging en opvoeding of voor onderzoek. Er moet een ondertoezichtstelling lopen, want de machtiging gaat naar de instelling die daarmee is belast. -/
@[artikel "1:265b" 1]
def art1_265b_grond (ondertoezichtstelling noodzakelijkOpvoeding noodzakelijkOnderzoek : Bool) : Bool := ondertoezichtstelling && (noodzakelijkOpvoeding || noodzakelijkOnderzoek)

/-- Art. 1:265a en 1:265c: het kind mag dag en nacht buiten het gezin worden geplaatst: hoogstens een jaar (zonder verlenging) en alleen als de plaatsing binnen drie maanden is begonnen. -/
@[artikel "1:265a", artikel "1:265b" 3, artikel "1:265c" 1, artikel "1:265c" 3]
def Uithuisplaatsing.geldtOp (u : Uithuisplaatsing) (op : Dag) : Bool :=
  decide (u.machtiging ≤ op) && decide (op ≤ min u.tot (Kalender.jarenLater u.machtiging 1)) &&
    (decide (op ≤ Kalender.maandenLater u.machtiging 3) || u.uitgevoerd.any fun d => decide (d ≤ Kalender.maandenLater u.machtiging 3))

/-- **Een machtiging op de plank vervalt na drie maanden**, ook als de rechter haar voor een jaar gaf. Is er wel op tijd uitgevoerd, dan blijft zij gelden. -/
theorem art1_265c_plank :
    let u (d : Option Dag) : Uithuisplaatsing := { machtiging := Datum.nr ⟨2023, 11, 8⟩, tot := Datum.nr ⟨2024, 11, 8⟩, uitgevoerd := d }
    (u none).geldtOp (Datum.nr ⟨2024, 2, 8⟩) = true ∧ (u none).geldtOp (Datum.nr ⟨2024, 2, 9⟩) = false ∧
      (u (some (Datum.nr ⟨2024, 1, 15⟩))).geldtOp (Datum.nr ⟨2024, 2, 9⟩) = true := by decide +kernel

/-- Art. 1:265d lid 1: de instelling kan de plaatsing beëindigen als zij niet meer nodig is en het belang van het kind zich niet verzet. Lid 2 (wat de ander kan vragen): beëindigen, bekorten of afzien van een andere verblijfplaats, het laatste
niet als de rechter die al goedkeurde (art. 1:265i). -/
@[artikel "1:265d" 1, artikel "1:265d" 2]
def art1_265d_magBeeindigen (nogNoodzakelijk belangVerzet : Bool) : Bool := !nogNoodzakelijk && !belangVerzet

/-- Art. 1:265e lid 1: welk deel van het gezag de instelling kan krijgen. -/
@[artikel "1:265e" 1]
inductive Gezagsdeel where
  | aanmeldingOnderwijs
  | medischeToestemming (leeftijd : Nat) (kanBelangenWaarderen : Bool)
  | aanvraagVerblijfsvergunning
  deriving DecidableEq, Repr

/-- Art. 1:265e lid 1 onder b, 1:265h en 1:268 lid 1 onder b: over een medische behandeling beslist een ander dan het kind zelf alleen als het jonger dan twaalf is of zijn belangen niet redelijk kan waarderen. -/
@[artikel "1:265e" 1, artikel "1:265h" 1, artikel "1:265h" 2, artikel "1:268" 1]
def medischOnderVervanging (leeftijd : Nat) (kanBelangenWaarderen : Bool) : Bool := decide (leeftijd < 12) || !kanBelangenWaarderen

@[artikel "1:265e" 1]
def Gezagsdeel.kan (g : Gezagsdeel) (noodzakelijkVoorUitvoering : Bool) : Bool := noodzakelijkVoorUitvoering && match g with
  | .aanmeldingOnderwijs | .aanvraagVerblijfsvergunning => true
  | .medischeToestemming l k => medischOnderVervanging l k

/-- Art. 1:265e lid 2–4: niet langer dan de machtiging duurt; per keer hoogstens een jaar erbij; te wijzigen bij gewijzigde omstandigheden. -/
@[artikel "1:265e" 2, artikel "1:265e" 3, artikel "1:265e" 4]
def art1_265e_duurGeldig (gezagsdeelTot machtigingTot : Dag) : Bool := decide (gezagsdeelTot ≤ machtigingTot)

/-- Art. 1:265h: de kinderrechter vervangt de toestemming van de ouder voor een behandeling tegen ernstig gevaar voor de gezondheid. -/
@[artikel "1:265h" 1, artikel "1:265h" 2]
def art1_265h_vervangbaar (leeftijd : Nat) (kanBelangenWaarderen ernstigGevaar geweigerd : Bool) : Bool := medischOnderVervanging leeftijd kanBelangenWaarderen && ernstigGevaar && geweigerd

/-- **Voor een oordeelkundig kind van twaalf of ouder kan niemand de toestemming overnemen**, ook niet als zijn leven in gevaar is; Boek 1 voorziet dan alleen in dezelfde regel voor schorsing van het gezag. -/
theorem art1_265h_oordeelkundig (l : Nat) (h : 12 ≤ l) (e g : Bool) : art1_265h_vervangbaar l true e g = false := by
  have : ¬ l < 12 := by omega
  simp [art1_265h_vervangbaar, medischOnderVervanging, this]

/-- Art. 1:265f lid 1: contact beperken alleen voor zover en zolang de uithuisplaatsing dat nodig maakt, en alleen tegenover een ouder met gezag. Lid 2: het geldt als schriftelijke aanwijzing, waartegen art. 1:264 openstaat. -/
@[artikel "1:265f" 1, artikel "1:265f" 2]
def art1_265f_contactBeperken (u : Uithuisplaatsing) (op : Dag) (noodzakelijk ouderMetGezag : Bool) : Bool := u.geldtOp op && noodzakelijk && ouderMetGezag

/-- Art. 1:265g lid 1: tijdens het toezicht een regeling over zorg of omgang als het kind dat nodig heeft; lid 2: wijziging op de gewone grond. Lid 3: na het toezicht loopt zij door als regeling naar art. 1:253a lid 2 onder a of 1:377a lid 2. -/
@[artikel "1:265g" 1, artikel "1:265g" 3]
inductive Regelingsstatus where
  | tijdensToezicht
  | zorgregeling253a
  | omgangsregeling377a
  deriving DecidableEq, Repr

@[artikel "1:265g" 3]
def art1_265g_status (toezichtLoopt ouderHeeftGezag : Bool) : Regelingsstatus :=
  if toezichtLoopt then .tijdensToezicht else if ouderHeeftGezag then .zorgregeling253a else .omgangsregeling377a

/-- Art. 1:265i lid 1 en 2: na een jaar in een pleeggezin heeft de instelling toestemming van de rechter nodig om het kind te verplaatsen; die wordt alleen geweigerd als dat voor het kind nodig is. -/
@[artikel "1:265i" 1, artikel "1:265i" 2]
def art1_265i_magVerplaatsen (sinds op : Datum) (toestemmingKinderrechter : Bool) : Bool := !pleegjaar sinds op || toestemmingKinderrechter

/-- Lid 3: bij een weigering kan de rechter toezicht en machtiging hoogstens een jaar laten doorlopen; de instelling moet dan plaatsen. -/
@[artikel "1:265i" 3]
def art1_265i_lid3_tot (weigering bepaald : Dag) : Dag := min bepaald (Kalender.jarenLater weigering 1)

/-- Art. 1:265j: uiterste dag waarop de instelling de raad inlicht: twee maanden voor het einde (niet verlengen, of verlengen na twee jaar), een maand voor een tussentijdse beëindiging. -/
@[artikel "1:265j" 1, artikel "1:265j" 2, artikel "1:265j" 3]
inductive Raadsmelding where
  | nietVerlengen
  | tussentijdsBeeindigen
  | verlengenNaTweeJaar
  deriving DecidableEq, Repr

def Raadsmelding.maandenVooraf : Raadsmelding → Nat
  | .tussentijdsBeeindigen => 1
  | _ => 2

/-- Is op tijd gemeld? De melding ligt minstens zoveel maanden voor het einde. -/
@[artikel "1:265j" 1, artikel "1:265j" 2, artikel "1:265j" 3]
def Raadsmelding.opTijd (r : Raadsmelding) (melding einde : Dag) : Bool := decide (Kalender.maandenLater melding r.maandenVooraf ≤ einde)

/-- Art. 1:265j lid 3: na twee jaar toezicht met uithuisplaatsing hoort bij het verlengingsverzoek een advies van de raad. -/
@[artikel "1:265j" 3]
def art1_265j_adviesNodig (metUithuisplaatsing : Bool) (sinds verzoek : Dag) : Bool := metUithuisplaatsing && decide (Kalender.jarenLater sinds 2 ≤ verzoek)

/-- Art. 1:265k: schriftelijk en zonder advocaat, behalve een geschil over de uitvoering (art. 1:262b); de instelling zelf heeft nooit een advocaat nodig (lid 4) en stuurt het hulpverleningsplan en een verslag mee, ook aan de raad (lid 2 en 3). -/
@[artikel "1:265k" 1, artikel "1:265k" 2, artikel "1:265k" 3, artikel "1:265k" 4]
def art1_265k_advocaatNodig (b : Kinderrechtbesluit) (p : Jeugdpartij) : Bool := b == .geschilUitvoering && p != .gecertificeerdeInstelling

/-- **Een kind van twaalf kan zonder advocaat een aanwijzing aanvechten, maar niet een geschil over de uitvoering voorleggen.** -/
theorem art1_265k_kind : art1_265k_advocaatNodig .vervallenAanwijzing .minderjarige = false ∧ art1_265k_advocaatNodig .geschilUitvoering .minderjarige = true := by decide

vereist Jeugdwet art "4.1.3" voor art1_263_magAanwijzen omdat "art. 1:263 lid 1 en 1:265k lid 2: het plan van de gecertificeerde instelling"
vereist Jeugdwet art "4.2.1" voor art1_262b_ontvankelijk omdat "art. 1:262b: de klachtregeling"
vereist Jeugdwet art "6.1.2" lid 1 voor Uithuisplaatsing.geldtOp omdat "art. 1:265b lid 3: machtiging gesloten jeugdhulp"
vereist Jeugdwet art "6.1.3" lid 1 voor Uithuisplaatsing.geldtOp omdat "art. 1:265b lid 3: spoedmachtiging gesloten jeugdhulp"

/-! ## Schorsing en beëindiging van gezag (art. 1:266–1:278) -/

/-- Art. 1:266 lid 2: schorsing staat niet in de weg aan beëindiging, maar de gronden van lid 1 blijven nodig. -/
@[artikel "1:266" 1, artikel "1:266" 2]
def art1_266_ouder (f : Beeindigingsfeiten) (_geschorst : Bool) : Bool := art1_266_327_kanBeeindigen .ouderlijkGezag f

/-- Art. 1:267a en 1:269: in plaats van een afgewezen beëindiging of een schorsing kan de rechtbank zelf onder toezicht stellen, als de grond van art. 1:255 er is. -/
@[artikel "1:267a", artikel "1:269"]
def art1_267a_toezichtInPlaatsVan (f : Toezichtsfeiten) : Bool := f.grond

/-- Art. 1:268 lid 1: schorsing van het gezag, bij een ernstig vermoeden van een grond voor beëindiging en een acute bedreiging, of als een ouder een noodzakelijke behandeling weigert. -/
@[artikel "1:268" 1]
def art1_268_kanSchorsen (ernstigVermoedenBeeindiging acuutEnErnstig : Bool) (leeftijd : Nat) (kanBelangenWaarderen gevaarGezondheid geweigerd : Bool) : Bool :=
  (ernstigVermoedenBeeindiging && acuutEnErnstig) || art1_265h_vervangbaar leeftijd kanBelangenWaarderen gevaarGezondheid geweigerd

/-- Wie tijdens een schorsing of na een beëindiging het gezag heeft. -/
@[artikel "1:268" 2, artikel "1:268" 3, artikel "1:274" 1, artikel "1:275" 1]
inductive Opvolger where
  | andereOuder
  | voorlopigeVoogdijInstelling
  | voogd
  deriving DecidableEq, Repr

/-- Art. 1:268 lid 2 en 3: bij gezamenlijk gezag gaat de andere ouder alleen door, tenzij de kinderrechter een instelling met de voorlopige voogdij belast (dan is ook zijn gezag geschorst). -/
@[artikel "1:268" 2, artikel "1:268" 3]
def art1_268_opvolger (gezamenlijk beideGeschorst instellingBelast : Bool) : Opvolger :=
  if gezamenlijk && !beideGeschorst && !instellingBelast then .andereOuder else .voorlopigeVoogdijInstelling

/-- Art. 1:274 lid 1 en 2 en 1:275 lid 1: na een beëindiging. De ouder die geen gezag had, krijgt het alleen op verzoek en als de rechtbank het noodzakelijk vindt voor het kind; anders komt er een voogd. -/
@[artikel "1:274" 1, artikel "1:274" 2, artikel "1:275" 1]
def art1_274_opvolger (gezamenlijk beideBeeindigd andereOuderVraagt noodzakelijkVoorKind : Bool) : Opvolger :=
  if gezamenlijk then (if beideBeeindigd then .voogd else .andereOuder) else if andereOuderVraagt && noodzakelijkVoorKind then .andereOuder else .voogd

/-- **Na beëindiging van het gezag is de drempel voor de andere ouder hoger dan na overlijden of onbevoegdheid.** Bij beëindiging moet zijn gezag noodzakelijk zijn; na overlijden (art. 1:253g) en onbevoegdheid (art. 1:253q) volstaat dat het belang van het kind zich
niet verzet. -/
theorem art1_274_drempel (b : Belangenweging) (h : b.verzet = false) :
    art1_274_opvolger false false true false = .voogd ∧ art1_253q_gevolg false false true b = .andereOuderDoorRechter := by
  simp [art1_274_opvolger, art1_253q_gevolg, Gezagsverzoek.toets, Gezagstoets.toewijzen, h]

/-- Art. 1:274 lid 3: een afwijzing kan later worden gewijzigd, op verzoek van die ouder en alleen om omstandigheden waarmee de rechter geen rekening kon houden. -/
@[artikel "1:274" 3]
def art1_274_wijzigen (verzoekOuder nieuweOmstandigheden : Bool) : Bool := verzoekOuder && nieuweOmstandigheden

/-- Art. 1:275 lid 2 en 3: ieder die bevoegd is tot voogdij kan erom vragen; vroegen de pleegouders de beëindiging, dan gaan zij voor als zij het kind al een jaar verzorgden en bevoegd zijn. -/
@[artikel "1:275" 2, artikel "1:275" 3]
def art1_275_voorkeurPleegouders (opVerzoekPleegouders bevoegd : Bool) (sinds verzoek : Datum) : Bool := opVerzoekPleegouders && bevoegd && pleegjaar sinds verzoek

/-- Art. 1:276 lid 1: de ouder die het bewind voerde, legt rekening en verantwoording af aan zijn opvolger. Lid 2 en 3: voor gemeenschappelijke goederen van kinderen onder verschillend gezag kan één bewindvoerder komen, tot de verdeling. Is hij een ouder, dan
gelden de regels voor ouders (art. 1:253k), anders die voor het bewind van de voogd. -/
@[artikel "1:276" 1, artikel "1:276" 2, artikel "1:276" 3]
def art1_276_regels (bewindvoerderIsOuder : Bool) : String := if bewindvoerderIsOuder then "1:253k" else "titel 14, afdeling 6, paragraaf 10"

/-- Art. 1:277 lid 1 en 2: herstel in het gezag. Heeft de andere ouder het gezag gekregen, dan is daarnaast een wijzigingsgrond nodig, tenzij de ouders samen vragen. -/
@[artikel "1:277" 1, artikel "1:277" 2]
def art1_277_herstel (belangKind duurzaamInStaat andereOuderHeeftGezag alleenVerzocht grond : Bool) : Bool :=
  belangKind && duurzaamInStaat && (!(andereOuderHeeftGezag && alleenVerzocht) || grond)

/-- Een ouder kan het gezag kwijtraken omdat hij het "binnen een aanvaardbare termijn" niet kan dragen en het later terugkrijgen: art. 1:277 stelt geen termijn. -/
theorem art1_277_altijdMogelijk (g : Bool) : art1_277_herstel true true false g false = true := by cases g <;> rfl

/-- Art. 1:278 lid 1: ook de raad kan herstel vragen (zie `Kinderrechtbesluit.herstelGezag`). Lid 2: een proeftijd van hoogstens zes maanden, waarin het kind bij de ouder woont. -/
@[artikel "1:278" 1, artikel "1:278" 2]
def art1_278_proeftijdGeldig (van tot : Dag) : Bool := decide (tot ≤ Kalender.maandenLater van 6)

end Wetgeving.BurgerlijkWetboek
