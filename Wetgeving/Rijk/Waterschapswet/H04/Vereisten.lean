import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.Gemeentewet.H02.Samenstelling
import Wetgeving.Rijk.Kieswet.HB.Kiesrecht
import Wetgeving.Rijk.Waterschapswet.H04.Samenstelling

/-!
# Waterschapswet: vereisten, onverenigbare betrekkingen, eed en verboden handelingen (art. 31–34, 47, 50, 51ae–51ah, 51an, 51d en 51e)

Bron: BWBR0005108, toestand van 1 januari 2026.
<https://wetten.overheid.nl/BWBR0005108/2026-01-01>

De regels voor bestuursleden, voorzitter, rekenkamerleden en ombudsman staan hier bij elkaar. De verboden handelingen zijn dezelfde begrippen als in art. 15 Gemeentewet.
-/

namespace Wetgeving.Waterschapswet

/-! ## Art. 31 lid 1, 31a en 31b: wie lid kan zijn -/

/-- Art. 31 lid 1: ingezetene van het waterschap, achttien jaar en niet uitgesloten van het kiesrecht (art. B 5 Kieswet). Wie de natuur vertegenwoordigt, hoeft er niet te wonen. `gebied`: de gemeenten in het waterschap; bij een gemeente die er deels in
ligt, telt `gebied` alleen het deel erbinnen. De feiten in `Kieswet.Persoon` gelden hier voor `dag`. -/
@[artikel "31" 1]
def art31_vereisten {G : Type} (c : Categorie) (p : Kieswet.Persoon G) (gebied : G → Bool) (dag : Datum) : Bool :=
  (p.woontIn gebied || c == .natuur) && Datum.leeftijdBereikt p.geboren dag 18 && !p.ontzet dag

/-- Een natuurorganisatie kan dus iemand van buiten sturen; een landbouworganisatie niet. -/
theorem art31_natuurVanBuiten {G : Type} (p : Kieswet.Persoon G) (g : G → Bool) (d : Datum) (h : p.woontIn g = false) (hl : Datum.leeftijdBereikt p.geboren d 18 = true) (ho : p.ontzet d = false) :
    art31_vereisten .natuur p g d = true ∧ art31_vereisten .ongebouwd p g d = false ∧ art31_vereisten .ingezetenen p g d = false := by
  simp [art31_vereisten, h, hl, ho]

/-- Art. 18 lid 4: wie geen onderdaan van een EU-lidstaat is, laat bij een geborgde zetel met een afschrift zien of hij rechtmatig verblijft (art. B 3 lid 2 onder a Kieswet). -/
@[artikel "18" 4]
def art18_lid4_bewijsNodig {G : Type} (p : Kieswet.Persoon G) : Bool := !p.unieburger

/-- Iemand uit een land buiten de EU, zonder verblijfsrecht, die in het waterschap woont. -/
@[artikel "18" 4, artikel "31" 1]
def zonderVerblijfsrecht : Kieswet.Persoon Nat := { geboren := ⟨1980, 1, 1⟩, nederlander := false, unieburger := false, woonplaats := .gemeente 1 }

/-- **Wie mag kiezen, mag ook in het bestuur; maar wie in het bestuur mag, mag niet altijd kiezen.** Art. 31 lid 1 stelt geen eis aan nationaliteit of verblijf, art. B 2a Kieswet wel. Art. 18 lid 4 vraagt om een bewijs van rechtmatig verblijf "waaruit
blijkt of hij voldoet aan de vereisten", maar geen artikel van de Waterschapswet maakt daar een vereiste van. -/
theorem art31_ruimerDanKiesrecht {G : Type} (p : Kieswet.Persoon G) (g : G → Bool) (d : Datum) (c : Categorie) (h : Kieswet.art_B2a_kiesgerechtigd g p ⟨d, d⟩ = true) : art31_vereisten c p g d = true ∧
    art31_vereisten .ongebouwd zonderVerblijfsrecht (· == 1) ⟨2026, 12, 1⟩ = true ∧ Kieswet.art_B2a_kiesgerechtigd (· == 1) zonderVerblijfsrecht ⟨⟨2026, 12, 1⟩, ⟨2026, 12, 1⟩⟩ = false ∧ art18_lid4_bewijsNodig zonderVerblijfsrecht = true := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide⟩
  simp only [Kieswet.art_B2a_kiesgerechtigd, Kieswet.Persoon.achttien, Bool.and_eq_true] at h
  simp [art31_vereisten, h.1.1.1.1, h.1.1.1.2, h.2]

/-- Art. 31b: wie sinds de laatste periodieke verkiezing wegens strijd met art. 33 vervallen is verklaard, kan geen tussentijds opengevallen plaats krijgen. -/
@[artikel "31b"]
def art31b_benoembaar (tussentijds vervallenVerklaardSindsVerkiezing : Bool) : Bool := !(tussentijds && vervallenVerklaardSindsVerkiezing)

/-- Art. 31a: blijft een lid van het dagelijks bestuur na de verkiezing lid van het algemeen bestuur? Alleen als hij is toegelaten; tot zijn aftreden blijft hij wel dagelijks bestuurder (art. 41 lid 4). -/
@[artikel "31a"]
def art31a_lidAlgemeenBestuur (toegelatenNaStemming : Bool) : Bool := toegelatenNaStemming

/-- **Wie zijn zetel verspeelde door een verboden handeling, komt langs geen van beide wegen tussentijds terug**: ook als opvolger valt hij af (art. W 2 lid 1 onder h Kieswet). -/
theorem art31b_opvolger (v t : Bool) : Kieswet.art_W2_inAanmerking { h_nietBenoembaar := !art31b_benoembaar true v } = !v ∧ art31b_benoembaar false v = true ∧ art31a_lidAlgemeenBestuur t = t := by cases v <;> decide +revert

/-! ## Art. 31 lid 2, 47 lid 1 en 51af: onverenigbare betrekkingen -/

/-- De ambten met een eigen lijst van onverenigbare betrekkingen. Een lid van het dagelijks bestuur van buiten het algemeen bestuur volgt art. 31 (art. 45). -/
@[artikel "31" 2, artikel "47" 1, artikel "51af" 1, artikel "45"]
inductive Ambt where
  | bestuurslid | voorzitter | rekenkamerlid
  deriving DecidableEq, Repr

/-- De betrekkingen uit de drie lijsten. `betrokken`: van de provincie waarin het waterschap ligt; `eigen`: van het eigen waterschap. -/
@[artikel "31" 2, artikel "47" 1, artikel "51af" 1]
inductive Betrekking where
  | minister | staatssecretaris | lidRaadVanState | lidAlgemeneRekenkamer | nationaleOmbudsman | substituutOmbudsman
  | commissaris (betrokken : Bool)
  | lidProvincialeStaten
  | gedeputeerde (betrokken : Bool)
  | secretarisProvincie (betrokken : Bool)
  | griffierProvincie (betrokken : Bool)
  | burgemeester | wethouder | raadslid
  /-- Ombudsman of lid van de ombudscommissie van het waterschap (art. 51b lid 1 en 51i). -/
  | ombudsman
  | lidAlgemeenBestuur (eigen : Bool)
  | lidDagelijksBestuur (eigen : Bool)
  | voorzitter (eigen : Bool)
  | lidRekenkamer
  /-- In dienst van het waterschap of uit anderen hoofde ondergeschikt. -/
  | ambtenaar
  /-- Niet in dienst of ondergeschikt, maar "werkzaam ten behoeve van dat waterschap". -/
  | ambtenaarTenBehoeveVan
  /-- Ambtenaar van de provincie met een taak in het toezicht op het waterschap. -/
  | toezichtProvincie
  /-- Idem van de Staat. -/
  | toezichtRijk
  | wettelijkAdviseur
  /-- Vrijwilliger of ander persoon die niet bij wijze van beroep hulpdiensten verricht, zoals een dijkwacht, en daarvoor aan het waterschap ondergeschikt is. -/
  | vrijwilligeHulpverlener
  deriving DecidableEq, Repr

/-- Onder welke letter van art. 31 lid 2, 47 lid 1 of 51af lid 1 de betrekking staat; `none`: zij staat er niet. De voorzitter van een ander waterschap is lid van het dagelijks bestuur daarvan (art. 40 lid 1). -/
@[artikel "31" 2, artikel "47" 1, artikel "51af" 1]
def onderdeel (a : Ambt) (b : Betrekking) : Option Char :=
  match b, a with
  | .minister, _ => some 'a'
  | .staatssecretaris, _ => some 'b'
  | .lidRaadVanState, _ => some 'c'
  | .lidAlgemeneRekenkamer, _ => some 'd'
  | .nationaleOmbudsman, _ => some 'e'
  | .substituutOmbudsman, _ => some 'f'
  | .commissaris b, .rekenkamerlid => if b then some 'g' else none
  | .commissaris _, _ => some 'g'
  | .lidProvincialeStaten, .rekenkamerlid => none
  | .lidProvincialeStaten, _ => some 'h'
  | .gedeputeerde b, .rekenkamerlid => if b then some 'h' else none
  | .gedeputeerde _, _ => some 'i'
  | .secretarisProvincie b, .rekenkamerlid => if b then some 'i' else none
  | .secretarisProvincie _, _ => some 'j'
  | .griffierProvincie b, .rekenkamerlid => if b then some 'j' else none
  | .griffierProvincie _, _ => some 'k'
  | .burgemeester, .bestuurslid => some 'l'
  | .burgemeester, .voorzitter => some 'm'
  | .wethouder, .bestuurslid => some 'm'
  | .wethouder, .voorzitter => some 'n'
  | .ombudsman, .voorzitter => some 'o'
  | .ombudsman, _ => some 'n'
  | .lidAlgemeenBestuur false, .bestuurslid | .lidDagelijksBestuur false, .bestuurslid | .voorzitter false, .bestuurslid => some 'q'
  | .lidAlgemeenBestuur _, .voorzitter => some 'l'
  | .lidAlgemeenBestuur true, .rekenkamerlid => some 'k'
  | .voorzitter true, .rekenkamerlid => some 'l'
  | .lidDagelijksBestuur true, .rekenkamerlid => some 'm'
  | .ambtenaar, .voorzitter | .vrijwilligeHulpverlener, .voorzitter => some 'p'
  | .ambtenaar, _ | .vrijwilligeHulpverlener, _ | .ambtenaarTenBehoeveVan, .bestuurslid => some 'o'
  | .toezichtProvincie, .voorzitter => some 'q'
  | .toezichtProvincie, _ | .toezichtRijk, .rekenkamerlid => some 'p'
  | .wettelijkAdviseur, .rekenkamerlid => some 'q'
  | _, _ => none

vereist WetNationaleOmbudsman art "9" lid 1 voor onderdeel omdat "onder f: de substituut-ombudsman"

/-- Art. 51af lid 2: van welke letter het artikel afwijkt voor vrijwillige hulpverleners. Art. 31 en 47 kennen die afwijking niet. -/
@[artikel "51af" 2]
def Ambt.afwijkingVan : Ambt → Option Char
  | .rekenkamerlid => some 'p'
  | .bestuurslid | .voorzitter => none

/-- Art. 31 lid 2, 47 lid 1 en 51af: is de betrekking onverenigbaar met het ambt? Interpretatiekeuze: de uitzondering voor vrijwilligers geldt voor de ambtenaar van het waterschap (`afwijking_verkeerdeLetter`). -/
@[artikel "31" 2, artikel "47" 1, artikel "51af" 1, artikel "51af" 2]
def onverenigbaar (a : Ambt) (b : Betrekking) : Bool := (onderdeel a b).isSome && !(b == .vrijwilligeHulpverlener && a.afwijkingVan.isSome)

/-- De betrekkingen, om de lijsten in hun geheel te kunnen vergelijken. -/
def Betrekking.alle : List Betrekking :=
  [.minister, .staatssecretaris, .lidRaadVanState, .lidAlgemeneRekenkamer, .nationaleOmbudsman, .substituutOmbudsman, .commissaris true, .commissaris false, .lidProvincialeStaten, .gedeputeerde true, .gedeputeerde false, .secretarisProvincie true,
    .secretarisProvincie false, .griffierProvincie true, .griffierProvincie false, .burgemeester, .wethouder, .raadslid, .ombudsman, .lidAlgemeenBestuur true, .lidAlgemeenBestuur false, .lidDagelijksBestuur true, .lidDagelijksBestuur false,
    .voorzitter true, .voorzitter false, .lidRekenkamer, .ambtenaar, .ambtenaarTenBehoeveVan, .toezichtProvincie, .toezichtRijk, .wettelijkAdviseur, .vrijwilligeHulpverlener]

/-- De letters die elke lijst gebruikt, op volgorde van `Betrekking.alle`; zo staat elke lijst compleet naast de tekst: a tot en met q. -/
theorem onderdeel_lijsten : String.ofList (Betrekking.alle.filterMap (onderdeel .bestuurslid)) = "abcdefgghiijjkklmnqqqoopo" ∧ String.ofList (Betrekking.alle.filterMap (onderdeel .voorzitter)) = "abcdefgghiijjkkmnollpqp" ∧
    String.ofList (Betrekking.alle.filterMap (onderdeel .rekenkamerlid)) = "abcdefghijnkmloppqo" := by decide

/-- **Ook hier wijst de uitzondering voor vrijwilligers naar de verkeerde letter.** Een dijkwacht is hooguit ambtenaar van het waterschap, en die staat onder o. Letter p is de ambtenaar met toezicht. In de Provinciewet staat dezelfde soort fout. -/
@[verkeerdeVerwijzing in "51af" lid 2, staat "51af" lid 1 onder "p", bedoeld "51af" lid 1 onder "o"]
theorem afwijking_verkeerdeLetter : Ambt.rekenkamerlid.afwijkingVan = onderdeel .rekenkamerlid .toezichtProvincie ∧ onderdeel .rekenkamerlid .ambtenaar = some 'o' ∧ onverenigbaar .rekenkamerlid .vrijwilligeHulpverlener = false ∧
    onverenigbaar .rekenkamerlid .ambtenaar = true ∧ onverenigbaar .bestuurslid .vrijwilligeHulpverlener = true ∧ onverenigbaar .voorzitter .vrijwilligeHulpverlener = true := by decide

/-- **Een raadslid mag waterschapsbestuurder zijn, een wethouder, burgemeester of statenlid niet.** Een burgemeester mag wel in de rekenkamer van het waterschap. -/
theorem raadslid_mag (a : Ambt) : onverenigbaar a .raadslid = false ∧ onverenigbaar .bestuurslid .wethouder = true ∧ onverenigbaar .bestuurslid .burgemeester = true ∧ onverenigbaar .bestuurslid .lidProvincialeStaten = true ∧
    onverenigbaar .rekenkamerlid .burgemeester = false ∧ onverenigbaar .rekenkamerlid (.commissaris false) = false := by cases a <;> decide

/-- **De lijsten sluiten niet op elkaar aan**: een lid van de rekenkamer mag niet in het bestuur zitten (art. 51af), maar art. 31 en 47 noemen de rekenkamer niet. Wie bestuurslid is en in de rekenkamer komt, verliest dus alleen die laatste plaats. -/
theorem rekenkamer_eenrichting : onverenigbaar .rekenkamerlid (.lidAlgemeenBestuur true) = true ∧ onverenigbaar .rekenkamerlid (.voorzitter true) = true ∧ onverenigbaar .bestuurslid .lidRekenkamer = false ∧ onverenigbaar .voorzitter .lidRekenkamer = false := by decide

/-- Een extra uitsluiting bij een gemeenschappelijke rekenkamer met provincies of gemeenten (art. 51an). -/
@[artikel "51an"]
inductive Art51an_Betrekking where
  /-- a: lid van provinciale staten of de raad van een deelnemer. -/
  | volksvertegenwoordiger
  /-- b. -/
  | ambtenaar
  /-- c: rijksambtenaar met toezicht op de deelnemer. -/
  | ambtenaarToezicht
  /-- d. -/
  | wettelijkAdviseur
  /-- Niet genoemd, anders dan in art. 79n Provinciewet. -/
  | burgemeesterOfWethouder
  deriving DecidableEq, Repr

@[inherit_doc Art51an_Betrekking, artikel "51an"]
def Art51an_Betrekking.onverenigbaar (metProvincieOfGemeente vanDeelnemer : Bool) : Art51an_Betrekking → Bool
  | .volksvertegenwoordiger | .ambtenaar | .ambtenaarToezicht | .wettelijkAdviseur => metProvincieOfGemeente && vanDeelnemer
  | .burgemeesterOfWethouder => false

/-- **Een burgemeester van een deelnemende gemeente kan volgens deze wet in de gemeenschappelijke rekenkamer zitten**, een raadslid niet. -/
theorem art51an_burgemeester (m d : Bool) : Art51an_Betrekking.burgemeesterOfWethouder.onverenigbaar m d = false ∧ onverenigbaar .rekenkamerlid .burgemeester = false ∧
    [Art51an_Betrekking.volksvertegenwoordiger, .ambtenaar, .ambtenaarToezicht, .wettelijkAdviseur].map (·.onverenigbaar m d) = [m && d, m && d, m && d, m && d] := by cases m <;> cases d <;> decide

/-- Art. 31 lid 3 met art. X 4a Kieswet: de laatste dag waarop een vertegenwoordiger van ongebouwd of natuur na een waarschuwing de zaak aan het algemeen bestuur kan voorleggen: de achtste. Voor de gekozen leden geldt de Kieswet rechtstreeks. -/
@[artikel "31" 3]
def art31_lid3_voorleggenUiterlijk (waarschuwing : Dag) : Dag := Kieswet.art_X3_uiterlijk waarschuwing

/-- Art. 31 lid 3: houdt het lid op lid te zijn? Als hij een vereiste mist of een verboden betrekking blijkt te vervullen. -/
@[artikel "31" 3]
def art31_lid3_eindigt {G : Type} (c : Categorie) (p : Kieswet.Persoon G) (gebied : G → Bool) (dag : Datum) (betrekkingen : List Betrekking) : Bool :=
  !art31_vereisten c p gebied dag || betrekkingen.any (onverenigbaar .bestuurslid)

/-- Verhuizen kost een boerenvertegenwoordiger zijn zetel, een natuurvertegenwoordiger niet; wethouder worden kost hem die altijd. -/
theorem art31_lid3_verhuizen : let p : Kieswet.Persoon Nat := { geboren := ⟨1980, 1, 1⟩, nederlander := true, unieburger := true, woonplaats := .gemeente 2 }
    art31_lid3_eindigt .ongebouwd p (· == 1) ⟨2026, 12, 1⟩ [] = true ∧ art31_lid3_eindigt .natuur p (· == 1) ⟨2026, 12, 1⟩ [.raadslid] = false ∧ art31_lid3_eindigt .natuur p (· == 1) ⟨2026, 12, 1⟩ [.wethouder] = true ∧
    art31_lid3_voorleggenUiterlijk (Datum.nr ⟨2026, 11, 2⟩) = Datum.nr ⟨2026, 11, 10⟩ := by decide +kernel

/-! ## Art. 32, 51ae en 51d lid 2: andere functies openbaar -/

/-- Art. 32, 51ae en 51d lid 2: bestuursleden, rekenkamerleden en de ombudsman maken andere functies openbaar: terstond, elektronisch én ter inzage op de secretarie. -/
@[artikel "32" 1, artikel "32" 2, artikel "51ae", artikel "51d" 2]
def functiesOpenbaar (terstond elektronisch terInzage : Bool) : Bool := terstond && elektronisch && terInzage

/-- Een webpagina alleen is niet genoeg. -/
theorem functiesOpenbaar_elkeEis (a b c : Bool) : functiesOpenbaar a b c = true ↔ a = true ∧ b = true ∧ c = true := by simp [functiesOpenbaar, and_assoc]

/-! ## Art. 34, 45, 50, 51ag, 51e en 51j: de eed -/

/-- Wie een eed of belofte aflegt. Een lid van het dagelijks bestuur alleen als hij met ontheffing van buiten het algemeen bestuur komt (art. 45); de anderen legden hem al af. -/
@[artikel "34" 1, artikel "45", artikel "50" 1, artikel "51ag" 1, artikel "51e" 1]
inductive Eedplichtige where
  | bestuurslid | dagelijksBestuurderVanBuiten | voorzitter | rekenkamerlid | ombudsman
  deriving DecidableEq, Repr

/-- In wiens handen. -/
@[artikel "34" 1, artikel "50" 1]
inductive Eedafnemer where
  /-- De voorzitter, in de vergadering van het algemeen bestuur. -/
  | voorzitterInVergadering
  /-- De commissaris van de Koning; bij een interprovinciaal waterschap de commissaris die het reglement aanwijst. -/
  | commissarisVanDeKoning
  deriving DecidableEq, Repr

@[inherit_doc Eedafnemer, artikel "34" 1, artikel "45", artikel "50" 1, artikel "51ag" 1, artikel "51e" 1]
def Eedplichtige.bij : Eedplichtige → Eedafnemer
  | .voorzitter => .commissarisVanDeKoning
  | .bestuurslid | .dagelijksBestuurderVanBuiten | .rekenkamerlid | .ombudsman => .voorzitterInVergadering

/-- Art. 34, 50, 51ag en 51e: de eed is geldig: zuivering, trouw en in de juiste handen. Ook in het Fries. -/
@[artikel "34" 1, artikel "34" 2, artikel "50" 1, artikel "50" 2, artikel "51ag" 1, artikel "51ag" 2, artikel "51e" 1, artikel "51e" 2]
def Eedplichtige.geldig (e : Eedplichtige) (zuivering trouw _metSlotformule _fries : Bool) (h : Eedafnemer) : Bool := zuivering && trouw && h == e.bij

/-- Alleen de voorzitter gaat naar de commissaris van de Koning. Taal en slotformule doen er niet toe. -/
theorem eed_elkeEis (e : Eedplichtige) (z t a b : Bool) : (e.bij = .commissarisVanDeKoning ↔ e = .voorzitter) ∧ e.geldig z t a b e.bij = (z && t) ∧ Eedplichtige.voorzitter.geldig true true a b .voorzitterInVergadering = false ∧
    Eedplichtige.bestuurslid.geldig true true a b .commissarisVanDeKoning = false := by cases e <;> cases z <;> cases t <;> cases a <;> cases b <;> decide

/-- Waarvoor een gift kan zijn gegeven om in het algemeen bestuur te komen. -/
@[artikel "34" 1, artikel "34" 2]
inductive Verkrijging where
  | gekozen | benoemd
  deriving DecidableEq, Repr

/-- Art. 34: welke verkrijging de zuiveringseed noemt: de Nederlandse tekst "gekozen of benoemd", de Friese alleen "beneamd". -/
@[artikel "34" 1, artikel "34" 2]
def art34_dekt (fries : Bool) (v : Verkrijging) : Bool := v == .benoemd || !fries

/-- **De Friese eed zwijgt over gekozen worden.** Wie voor zijn verkiezing iemand iets gaf, zweert in het Fries letterlijk niets onwaars. Sinds de ingezetenen hun vertegenwoordigers kiezen, geldt dat voor de meeste leden. -/
theorem art34_friesGekozen : art34_dekt true .gekozen = false ∧ art34_dekt false .gekozen = true ∧ (∀ f, art34_dekt f .benoemd = true) ∧ Categorie.ingezetenen.toegang = .verkiezing := by decide

/-! ## Art. 33, 45, 47 lid 3 en 51ah: verboden handelingen -/

/-- Art. 33 lid 1 onder d: is dit een van de genoemde overeenkomsten met het waterschap? -/
@[artikel "33" 1]
def art33_genoemd : Gemeentewet.Art15_Overeenkomst → Bool
  | .aannemenVanWerk | .werkBuitenDienstbetrekking | .verhurenRoerend | .betwisteVordering => true
  | .leverenRoerend omNiet => !omNiet
  | .verwervenOnroerend onderhands | .hurenOfPachten onderhands => onderhands
  | .andere => false

/-- Art. 33 lid 1 en 2: verboden, tenzij er ontheffing is; die kan alleen voor onderdeel d. -/
@[artikel "33" 1, artikel "33" 2, artikel "45", artikel "47" 3, artikel "51ah"]
def art33_verboden (h : Gemeentewet.Art15_Handeling) (ontheffing : Bool) : Bool :=
  match h with
  | .advocaatOfAdviseurInGeschil | .vertegenwoordigtDerdeBijLeveringOnroerend => true
  | .gemachtigdeInGeschil voorWederpartij => voorWederpartij
  | .vertegenwoordigtDerdeBij o => art33_genoemd o
  | .gaatAan o => art33_genoemd o && !ontheffing

/-- **Een boer in het bestuur kan niet zomaar een perceel van het waterschap pachten**, tenzij het openbaar wordt aangeboden of hij ontheffing heeft. -/
theorem art33_pacht (o : Bool) : art33_verboden (.gaatAan (.hurenOfPachten true)) false = true ∧ art33_verboden (.gaatAan (.hurenOfPachten false)) false = false ∧ art33_verboden (.gaatAan (.hurenOfPachten true)) true = false ∧
    art33_verboden (.vertegenwoordigtDerdeBij (.hurenOfPachten true)) o = true := by cases o <;> decide

/-- Wie ontheffing van art. 33 lid 1 onder d verleent. -/
@[artikel "33" 2, artikel "47" 3, artikel "51ah"]
inductive Ontheffer where
  | gedeputeerdeStaten | commissarisVanDeKoning
  deriving DecidableEq, Repr

@[inherit_doc Ontheffer, artikel "33" 2, artikel "47" 3, artikel "51ah"]
def Ambt.ontheffer : Ambt → Ontheffer
  | .bestuurslid | .rekenkamerlid => .gedeputeerdeStaten
  | .voorzitter => .commissarisVanDeKoning

/-- Art. 33 lid 3: voor wie het algemeen bestuur een gedragscode vaststelt. Voor de rekenkamer niet: art. 51ah noemt alleen lid 1 en 2. -/
@[artikel "33" 3]
def Ambt.gedragscode : Ambt → Bool
  | .bestuurslid | .voorzitter => true
  | .rekenkamerlid => false

/-- De twee uitzonderingspositities: de voorzitter gaat naar de commissaris, de rekenkamer krijgt geen gedragscode van het bestuur dat zij controleert. -/
theorem ambt_uitzonderingen (a : Ambt) : (a.ontheffer = .commissarisVanDeKoning ↔ a = .voorzitter) ∧ (a.gedragscode = false ↔ a = .rekenkamerlid) := by cases a <;> decide

/-- Art. 33 lid 4 met art. X 7a Kieswet: is een vertegenwoordiger van ongebouwd of natuur zijn lidmaatschap kwijt? Na een verboden handeling, een kans op mondelinge verdediging en afloop van het beroep, net als een gekozen lid. -/
@[artikel "33" 4]
def art33_lid4_vervallen (h : Gemeentewet.Art15_Handeling) (ontheffing gelegenheidVerdediging beroepAfgelopen : Bool) : Bool := Kieswet.art_X8_vervallenWerkt (art33_verboden h ontheffing) gelegenheidVerdediging beroepAfgelopen

/-- Zolang het beroep loopt, blijft hij lid. -/
theorem art33_lid4_elkeEis (v b : Bool) : art33_lid4_vervallen .advocaatOfAdviseurInGeschil false v b = (v && b) ∧ art33_lid4_vervallen (.gaatAan .aannemenVanWerk) true v b = false := by cases v <;> cases b <;> decide

end Wetgeving.Waterschapswet
