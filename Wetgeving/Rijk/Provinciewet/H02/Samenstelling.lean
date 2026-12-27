import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.Gemeentewet.H02.Samenstelling
import Wetgeving.Rijk.Provinciewet.H01.Begripsbepalingen

/-!
# Provinciewet, hoofdstuk II: de leden van provinciale staten (art. 7, 8, 10–16 en 27)

Bron: BWBR0005645, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0005645/2026-07-01>

De onverenigbare betrekkingen van statenlid (art. 13), gedeputeerde (35c), commissaris (67) en rekenkamerlid (79f), de eed (14, 40a, 64, 79g en 79t)
en de verboden handelingen (15, 40c, 68, 79h en 98) staan hier bij elkaar. Let op de nummers: art. 11 en 12 zijn omgewisseld ten opzichte van de
Gemeentewet.
-/

namespace Wetgeving.Provinciewet

/-! ## Art. 7 en 27: vertegenwoordiging zonder last -/

/-- Art. 7 en 27: provinciale staten vertegenwoordigen "de gehele bevolking" en hun leden stemmen "zonder last": een opdracht bindt niet. -/
@[artikel "7", artikel "27"]
def art27_stem {S : Type} (eigenKeuze : S) (_opdracht : Option S) : S := eigenKeuze

/-! ## Art. 8: het aantal leden -/

/-- Art. 8 lid 1: tot en met dit inwonertal zijn er zoveel leden. Daarboven zijn het er 55. -/
@[artikel "8" 1]
def art8_lid1_tabel : List (Nat × Nat) :=
  [(400000, 39), (500000, 41), (750000, 43), (1000000, 45), (1250000, 47), (1500000, 49), (1750000, 51), (2000000, 53)]

/-- Art. 8 lid 1: het aantal statenleden bij dit inwonertal. -/
@[artikel "8" 1]
def art8_lid1_statenleden (inwoners : Nat) : Nat := ((art8_lid1_tabel.find? fun r => decide (inwoners ≤ r.1)).map (·.2)).getD 55

/-- De tabel, aan weerszijden van elke grens. Elke stap is twee zetels. -/
theorem art8_grenzen : [400000, 400001, 500000, 500001, 750000, 750001, 1000000, 1000001, 1250000, 1250001, 1500000, 1500001, 1750000, 1750001, 2000000, 2000001].map
    art8_lid1_statenleden = [39, 41, 41, 43, 43, 45, 45, 47, 47, 49, 49, 51, 51, 53, 53, 55] := by decide

/-- Alle uitkomsten van art. 8. -/
theorem art8_lid1_uitkomst (n : Nat) : art8_lid1_statenleden n ∈ [39, 41, 43, 45, 47, 49, 51, 53, 55] := by
  unfold art8_lid1_statenleden
  cases h : art8_lid1_tabel.find? (fun r => decide (n ≤ r.1)) with
  | none => simp
  | some r =>
    have hm := List.mem_of_find?_eq_some h
    simp only [art8_lid1_tabel, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h | h | h | h | h <;> subst h <;> decide

/-- Provinciale staten hebben altijd een oneven aantal leden, net als een gemeenteraad. -/
theorem art8_oneven (n : Nat) : art8_lid1_statenleden n % 2 = 1 := by
  have h := art8_lid1_uitkomst n
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega

/-- Art. 8 lid 2: groei of krimp werkt pas "bij de eerstvolgende periodieke verkiezing". -/
@[artikel "8" 2]
def art8_lid2_statenleden (inwonersBijVorigeVerkiezing inwonersNu : Nat) (periodiekeVerkiezing : Bool) : Nat :=
  art8_lid1_statenleden (if periodiekeVerkiezing then inwonersNu else inwonersBijVorigeVerkiezing)

/-- Groeit een provincie halverwege over een grens, dan blijven er tot de verkiezing evenveel leden. -/
theorem art8_lid2_wacht (oud nieuw : Nat) : art8_lid2_statenleden oud nieuw false = art8_lid1_statenleden oud ∧
    art8_lid2_statenleden oud nieuw true = art8_lid1_statenleden nieuw := ⟨rfl, rfl⟩

/-! ## Art. 10 en 12: wie statenlid kan zijn -/

/-- Art. 10: Nederlander, ingezetene van de provincie, achttien jaar en niet uitgesloten van het kiesrecht. `provincie`: de gemeenten die in de
provincie liggen. De feiten in `Kieswet.Persoon` gelden hier voor `dag`. -/
@[artikel "10"]
def art10_vereisten {G : Type} (p : Kieswet.Persoon G) (provincie : G → Bool) (dag : Datum) : Bool :=
  p.nederlander && p.woontIn provincie && Datum.leeftijdBereikt p.geboren dag 18 && !p.ontzet dag

/-- Art. 12: wie sinds de laatste periodieke verkiezing wegens strijd met art. 15 van het lidmaatschap vervallen is verklaard, is niet benoembaar op een
tussentijds opengevallen plaats. -/
@[artikel "12"]
def art12_benoembaar (tussentijds vervallenVerklaardArt15SindsVerkiezing : Bool) : Bool := !(tussentijds && vervallenVerklaardArt15SindsVerkiezing)

/-! ## Art. 11: andere functies openbaar -/

/-- Art. 11, 79e en 79s lid 2: statenleden, rekenkamerleden en de ombudsman maken hun andere functies openbaar: terstond, elektronisch én ter inzage op
het provinciehuis. -/
@[artikel "11" 1, artikel "11" 2, artikel "79e", artikel "79s" 2]
def functiesOpenbaar (terstond elektronisch terInzage : Bool) : Bool := terstond && elektronisch && terInzage

/-! ## Art. 13, 35c, 67 en 79f: onverenigbare betrekkingen -/

/-- De ambten waarvoor de Provinciewet een lijst van onverenigbare betrekkingen kent. -/
@[artikel "13", artikel "35c", artikel "67", artikel "79f"]
inductive Ambt where
  | statenlid | gedeputeerde | commissaris | rekenkamerlid
  deriving DecidableEq, Repr

/-- De betrekkingen uit de vier lijsten. `eigen`: van dezelfde provincie; `inProvincie`: van een gemeente of waterschap dat in de provincie ligt. -/
@[artikel "13" 1, artikel "35c" 1, artikel "67", artikel "79f" 1]
inductive Betrekking where
  | minister | staatssecretaris | lidRaadVanState | lidAlgemeneRekenkamer | nationaleOmbudsman | substituutOmbudsman
  | statenlid (eigen : Bool)
  | commissaris (eigen : Bool)
  | gedeputeerde (eigen : Bool)
  | lidRekenkamer
  /-- Ombudsman of lid van de ombudscommissie van art. 79q lid 1. -/
  | ombudsman
  /-- Lid van een commissie van de provincie. -/
  | lidCommissie
  | raadslid
  | burgemeester (inProvincie : Bool)
  | wethouder (inProvincie : Bool)
  | lidGemeentelijkeRekenkamer (inProvincie : Bool)
  /-- Ambtenaar in dienst van de provincie of uit anderen hoofde aan het provinciebestuur ondergeschikt. -/
  | ambtenaar
  /-- Ambtenaar die niet in dienst of ondergeschikt is, maar wel "werkzaam ten behoeve van die provincie". -/
  | ambtenaarTenBehoeveVan
  /-- Ambtenaar van een gemeente. -/
  | ambtenaarGemeente (inProvincie : Bool)
  /-- Voorzitter, bestuurslid of ambtenaar van een waterschap. -/
  | waterschap (inProvincie : Bool)
  /-- Ambtenaar van een samenwerkingsverband; `toezichtGS`: een orgaan daarvan staat onder toezicht van gedeputeerde staten. -/
  | ambtenaarSamenwerkingsverband (toezichtGS : Bool)
  /-- Ambtenaar van de Staat met een taak in het toezicht op de provincie. -/
  | ambtenaarToezicht
  /-- Functionaris die krachtens wet of AMvB het provinciebestuur van advies dient. -/
  | wettelijkAdviseur
  /-- Vrijwilliger of ander persoon die uit hoofde van een wettelijke verplichting, niet bij wijze van beroep, hulpdiensten verricht, en daarvoor
  ambtenaar van de provincie is. -/
  | vrijwilligeHulpverlener
  deriving DecidableEq, Repr

/-- Onder welke letter van art. 13 lid 1, 35c lid 1, 67 of 79f lid 1 de betrekking staat; `none`: zij staat er niet. -/
@[artikel "13" 1, artikel "35c" 1, artikel "67", artikel "79f" 1]
def onderdeel (a : Ambt) (b : Betrekking) : Option Char :=
  match b, a with
  | .minister, _ => some 'a'
  | .staatssecretaris, _ => some 'b'
  | .lidRaadVanState, _ => some 'c'
  | .lidAlgemeneRekenkamer, _ => some 'd'
  | .nationaleOmbudsman, _ => some 'e'
  | .substituutOmbudsman, _ => some 'f'
  | .commissaris _, .statenlid | .commissaris _, .gedeputeerde => some 'g'
  | .commissaris true, .rekenkamerlid => some 'h'
  | .gedeputeerde _, .statenlid | .gedeputeerde _, .commissaris => some 'h'
  | .gedeputeerde true, .rekenkamerlid => some 'i'
  | .statenlid _, .gedeputeerde => some 'h'
  | .statenlid _, .commissaris | .statenlid true, .rekenkamerlid => some 'g'
  | .lidRekenkamer, .statenlid | .lidRekenkamer, .gedeputeerde | .lidRekenkamer, .commissaris => some 'i'
  | .ombudsman, .commissaris => some 'n'
  | .ombudsman, _ => some 'j'
  | .lidCommissie, .rekenkamerlid => some 'k'
  | .raadslid, .gedeputeerde => some 'k'
  | .raadslid, .commissaris => some 'j'
  | .burgemeester _, .gedeputeerde => some 'l'
  | .burgemeester _, .commissaris => some 'k'
  | .burgemeester true, .rekenkamerlid => some 'l'
  | .wethouder _, .gedeputeerde => some 'm'
  | .wethouder _, .commissaris => some 'l'
  | .wethouder true, .rekenkamerlid => some 'm'
  | .lidGemeentelijkeRekenkamer true, .gedeputeerde => some 'n'
  | .lidGemeentelijkeRekenkamer true, .commissaris => some 'm'
  | .ambtenaar, .statenlid | .vrijwilligeHulpverlener, .statenlid | .ambtenaarTenBehoeveVan, .statenlid => some 'k'
  | .ambtenaar, .rekenkamerlid | .vrijwilligeHulpverlener, .rekenkamerlid => some 'n'
  | .ambtenaar, _ | .vrijwilligeHulpverlener, _ => some 'o'
  | .ambtenaarGemeente true, .gedeputeerde | .ambtenaarGemeente true, .commissaris => some 'p'
  | .waterschap true, .gedeputeerde | .waterschap true, .commissaris => some 'q'
  | .ambtenaarSamenwerkingsverband true, .gedeputeerde | .ambtenaarSamenwerkingsverband true, .commissaris => some 'r'
  | .ambtenaarToezicht, .gedeputeerde | .ambtenaarToezicht, .commissaris => some 's'
  | .ambtenaarToezicht, .rekenkamerlid => some 'o'
  | .wettelijkAdviseur, .gedeputeerde | .wettelijkAdviseur, .commissaris => some 't'
  | .wettelijkAdviseur, .rekenkamerlid => some 'p'
  | _, _ => none

vereist WetNationaleOmbudsman art "9" lid 1 voor onderdeel omdat "onder f: de substituut-ombudsman"

/-- Art. 13 lid 3, 35c lid 3 en 79f lid 2: van welke letter het artikel afwijkt voor vrijwillige hulpverleners. Art. 67 kent die afwijking niet. -/
@[artikel "13" 3, artikel "35c" 3, artikel "79f" 2]
def Ambt.afwijkingVan : Ambt → Option Char
  | .statenlid => some 'k'
  | .gedeputeerde => some 'n'
  | .commissaris => none
  | .rekenkamerlid => some 'l'

/-- **Twee van de drie uitzonderingen voor vrijwilligers wijzen naar de verkeerde letter.** Een vrijwillige brandweerman is hooguit ambtenaar. Bij het
statenlid klopt de letter. Bij de gedeputeerde staat er n, het lid van een gemeentelijke rekenkamer, en bij het rekenkamerlid l, de burgemeester. -/
@[verkeerdeVerwijzing in "35c" lid 3, staat "35c" lid 1 onder "n", bedoeld "35c" lid 1 onder "o",
  verkeerdeVerwijzing in "79f" lid 2, staat "79f" lid 1 onder "l", bedoeld "79f" lid 1 onder "n"]
theorem afwijking_verkeerdeLetter : Ambt.statenlid.afwijkingVan = onderdeel .statenlid .ambtenaar ∧
    Ambt.gedeputeerde.afwijkingVan = onderdeel .gedeputeerde (.lidGemeentelijkeRekenkamer true) ∧ onderdeel .gedeputeerde .ambtenaar = some 'o' ∧
    Ambt.rekenkamerlid.afwijkingVan = onderdeel .rekenkamerlid (.burgemeester true) ∧ onderdeel .rekenkamerlid .ambtenaar = some 'n' := by decide

/-- Art. 13 lid 1 en 3, 35c lid 1 en 3, 67 en 79f: is de betrekking onverenigbaar met het ambt? Interpretatiekeuze: de uitzondering voor vrijwilligers
geldt voor de ambtenaar, ook waar de letter niet klopt (`afwijking_verkeerdeLetter`); naar de letter heeft zij daar geen betekenis. De uitzondering
voor een statenlid dat gedeputeerde wordt, staat in `magBeide`. -/
@[artikel "13" 1, artikel "13" 3, artikel "35c" 1, artikel "35c" 3, artikel "67", artikel "79f" 1, artikel "79f" 2]
def onverenigbaar (a : Ambt) (b : Betrekking) : Bool := (onderdeel a b).isSome && !(b == .vrijwilligeHulpverlener && a.afwijkingVan.isSome)

/-- Welke betrekking iemand met dit ambt in de eigen provincie heeft. -/
def Ambt.alsBetrekking : Ambt → Betrekking
  | .statenlid => .statenlid true
  | .gedeputeerde => .gedeputeerde true
  | .commissaris => .commissaris true
  | .rekenkamerlid => .lidRekenkamer

/-- De vier lijsten kloppen met elkaar: sluit het ene ambt het andere uit, dan ook omgekeerd, en geen twee ambten gaan samen. -/
theorem onverenigbaar_symmetrisch (a b : Ambt) : onverenigbaar a b.alsBetrekking = onverenigbaar b a.alsBetrekking ∧
    (a ≠ b → onverenigbaar a b.alsBetrekking = true) := by cases a <;> cases b <;> decide

/-- De betrekkingen, om de lijsten in hun geheel te kunnen vergelijken. -/
def Betrekking.alle : List Betrekking :=
  [.minister, .staatssecretaris, .lidRaadVanState, .lidAlgemeneRekenkamer, .nationaleOmbudsman, .substituutOmbudsman, .statenlid true, .statenlid false,
    .commissaris true, .commissaris false, .gedeputeerde true, .gedeputeerde false, .lidRekenkamer, .ombudsman, .lidCommissie, .raadslid, .burgemeester true,
    .burgemeester false, .wethouder true, .wethouder false, .lidGemeentelijkeRekenkamer true, .lidGemeentelijkeRekenkamer false, .ambtenaar,
    .ambtenaarTenBehoeveVan, .ambtenaarGemeente true, .ambtenaarGemeente false, .waterschap true, .waterschap false, .ambtenaarSamenwerkingsverband true,
    .ambtenaarSamenwerkingsverband false, .ambtenaarToezicht, .wettelijkAdviseur, .vrijwilligeHulpverlener]

/-- De letters die elke lijst gebruikt, op volgorde van `Betrekking.alle`; zo staat elke lijst compleet naast de tekst. -/
theorem onderdeel_lijsten : Ambt.statenlid.afwijkingVan = some 'k' ∧
    String.ofList (Betrekking.alle.filterMap (onderdeel .statenlid)) = "abcdefgghhijkkk" ∧
    String.ofList (Betrekking.alle.filterMap (onderdeel .gedeputeerde)) = "abcdefhhggijkllmmnopqrsto" ∧
    String.ofList (Betrekking.alle.filterMap (onderdeel .commissaris)) = "abcdefgghhinjkkllmopqrsto" ∧
    String.ofList (Betrekking.alle.filterMap (onderdeel .rekenkamerlid)) = "abcdefghijklmnopn" := by decide

/-- **Een statenlid mag wethouder, burgemeester of raadslid zijn, een gedeputeerde niet.** Ook een waterschapsbestuurder kan in provinciale staten zitten,
maar geen gedeputeerde of commissaris worden als het waterschap in de provincie ligt. -/
theorem statenlid_mag (i : Bool) : onverenigbaar .statenlid .raadslid = false ∧ onverenigbaar .statenlid (.wethouder i) = false ∧
    onverenigbaar .statenlid (.burgemeester i) = false ∧ onverenigbaar .statenlid (.waterschap i) = false ∧
    onverenigbaar .gedeputeerde .raadslid = true ∧ onverenigbaar .gedeputeerde (.wethouder i) = true ∧ onverenigbaar .gedeputeerde (.burgemeester i) = true ∧
    onverenigbaar .gedeputeerde (.waterschap i) = i ∧ onverenigbaar .commissaris (.waterschap i) = i := by cases i <;> decide

/-- **Alleen de commissaris kan geen vrijwillige brandweerman zijn** als die aan de provincie ondergeschikt is; de anderen wel. -/
theorem vrijwilliger (a : Ambt) : onverenigbaar a .vrijwilligeHulpverlener = (a == .commissaris) ∧ onverenigbaar a .ambtenaar = true := by cases a <;> decide

/-- Art. 13 lid 2 en 35c lid 2: statenlid en gedeputeerde tegelijk, na de verkiezing of zolang er geen opvolger in provinciale staten is.
Interpretatiekeuze: alleen in dezelfde provincie. Art. 35c lid 2 zegt dat ("van de provincie waar hij gedeputeerde is"), art. 13 lid 2 niet. -/
@[artikel "13" 2, artikel "35c" 2]
def magBeide (zelfdeProvincie : Bool) (s : Gemeentewet.Samenloop) : Bool :=
  zelfdeProvincie && match s with
    | .naVerkiezing gestemd afgetreden => gestemd && !afgetreden
    | .benoemdTotWethouder goedgekeurd geen => !goedgekeurd && !geen

/-! ## Art. 14, 40a, 64, 79g en 79t: de eed -/

/-- Wie een eed of belofte aflegt. -/
@[artikel "14" 1, artikel "40a" 1, artikel "64" 1, artikel "79g" 1, artikel "79t" 1]
inductive Eedplichtige where
  | ambt (a : Ambt)
  | ombudsman
  deriving DecidableEq, Repr

/-- In wiens handen de eed wordt afgelegd. -/
@[artikel "14" 1, artikel "40a" 1, artikel "64" 1, artikel "64" 2, artikel "79g" 1, artikel "79t" 1]
inductive Eedafnemer where
  /-- De voorzitter, in de vergadering van provinciale staten. -/
  | voorzitterVanDeStaten
  | koning
  /-- De minister van BZK; bij herbenoeming van de commissaris "daartoe door de Koning gemachtigd". -/
  | minister
  deriving DecidableEq, Repr

/-- Art. 14 lid 1, 40a lid 1, 64 lid 1 en 2, 79g lid 1 en 79t lid 1: mag de eed in deze handen? Alleen bij herbenoeming van de commissaris kan de minister
de Koning vervangen. -/
@[artikel "14" 1, artikel "40a" 1, artikel "64" 1, artikel "64" 2, artikel "79g" 1, artikel "79t" 1]
def Eedplichtige.magBij (e : Eedplichtige) (herbenoeming : Bool) (h : Eedafnemer) : Bool :=
  match e, h with
  | .ambt .commissaris, .koning => true
  | .ambt .commissaris, .minister => herbenoeming
  | .ambt .commissaris, .voorzitterVanDeStaten => false
  | _, h => h == .voorzitterVanDeStaten

/-- **De commissaris legt de eed nooit in de statenvergadering af**: hij is er zelf voorzitter van (art. 9). Bij zijn eerste benoeming kan alleen de Koning
de eed afnemen. -/
theorem eed_commissaris (r : Bool) (h : Eedafnemer) : (Eedplichtige.ambt .commissaris).magBij r .voorzitterVanDeStaten = false ∧
    ((Eedplichtige.ambt .commissaris).magBij false h = true ↔ h = .koning) ∧ (Eedplichtige.ambt .commissaris).magBij true .minister = true ∧
    (∀ a : Ambt, a ≠ .commissaris → (Eedplichtige.ambt a).magBij r h = (h == .voorzitterVanDeStaten)) ∧ Eedplichtige.ombudsman.magBij r h = (h == .voorzitterVanDeStaten) := by
  refine ⟨rfl, by cases h <;> decide, rfl, fun a ha => by cases a <;> first | exact absurd rfl ha | rfl, rfl⟩

/-- Art. 14, 40a, 64, 79g en 79t: de eed, of de verklaring en belofte, is geldig: zuivering, trouw en in de juiste handen. Ook in het Fries. -/
@[artikel "14" 1, artikel "14" 2, artikel "40a" 1, artikel "40a" 2, artikel "64" 1, artikel "64" 3, artikel "79g" 1, artikel "79g" 2, artikel "79t" 1, artikel "79t" 2]
def Eedplichtige.geldig (e : Eedplichtige) (herbenoeming zuivering trouw _metSlotformule _fries : Bool) (bij : Eedafnemer) : Bool :=
  zuivering && trouw && e.magBij herbenoeming bij

/-- Elke eis telt; taal en slotformule niet. -/
theorem eed_elkeEis (e : Eedplichtige) (r z t g f g' f' : Bool) (h : Eedafnemer) : e.geldig r z t g f h = (z && t && e.magBij r h) ∧
    e.geldig r z t g f h = e.geldig r z t g' f' h := ⟨rfl, rfl⟩

/-- Art. 14 lid 1, 40a lid 1, 79g lid 1 en 79t lid 1: "Alvorens hun functie te kunnen uitoefenen". Bij de commissaris (art. 64) ontbreken die woorden. -/
@[artikel "14" 1, artikel "40a" 1, artikel "64" 1, artikel "79g" 1, artikel "79t" 1]
def Eedplichtige.magUitoefenen (e : Eedplichtige) (beedigd : Bool) : Bool := e == .ambt .commissaris || beedigd

/-- Zonder eed kan alleen de commissaris aan het werk. -/
theorem eed_zonder (e : Eedplichtige) : (e.magUitoefenen false = true ↔ e = .ambt .commissaris) ∧ e.magUitoefenen true = true := by
  simp [Eedplichtige.magUitoefenen]

/-! ## Art. 15, 40c, 68, 79h en 98: verboden handelingen -/

/-- Art. 15 lid 1 onder d: is dit een van de genoemde overeenkomsten met de provincie? -/
@[artikel "15" 1]
def art15_genoemd : Gemeentewet.Art15_Overeenkomst → Bool
  | .aannemenVanWerk | .werkBuitenDienstbetrekking | .verhurenRoerend | .betwisteVordering => true
  | .leverenRoerend omNiet => !omNiet
  | .verwervenOnroerend onderhands | .hurenOfPachten onderhands => onderhands
  | .andere => false

/-- Art. 15 lid 1 en 2: verboden, tenzij er ontheffing is. Ontheffing kan alleen voor onderdeel d. -/
@[artikel "15" 1, artikel "15" 2]
def art15_verboden (h : Gemeentewet.Art15_Handeling) (ontheffing : Bool) : Bool :=
  match h with
  | .advocaatOfAdviseurInGeschil => true
  | .gemachtigdeInGeschil voorWederpartij => voorWederpartij
  | .vertegenwoordigtDerdeBij o => art15_genoemd o
  | .vertegenwoordigtDerdeBijLeveringOnroerend => true
  | .gaatAan o => art15_genoemd o && !ontheffing

/-- Voor wie art. 15 lid 1 en 2 geldt, rechtstreeks of overeenkomstig. -/
@[artikel "15" 1, artikel "40c" 1, artikel "68" 1, artikel "79h", artikel "98"]
inductive Art15_Persoon where
  | ambt (a : Ambt)
  | secretaris | griffier
  deriving DecidableEq, Repr

/-- Art. 15 lid 2, ook via 40c lid 1, 68 lid 1, 79h en 98: ontheffing van onderdeel d geeft de minister van BZK, voor iedereen. -/
@[artikel "15" 2, artikel "40c" 1, artikel "68" 1, artikel "79h", artikel "98"]
def Art15_Persoon.ontheffer (_ : Art15_Persoon) : Minister := .onzeMinister

/-- Art. 15 lid 3, 40c lid 2 en 68 lid 2: voor wie provinciale staten een gedragscode moeten vaststellen. Voor de rekenkamer niet: art. 79h noemt alleen
lid 1 en 2. -/
@[artikel "15" 3, artikel "40c" 2, artikel "68" 2]
def Ambt.gedragscodeDoorStaten : Ambt → Bool
  | .rekenkamerlid => false
  | _ => true

/-- Art. 16: het reglement van orde van provinciale staten stellen zij zelf vast. -/
@[artikel "16"]
def art16_vaststeller : Orgaan := .staten

end Wetgeving.Provinciewet
