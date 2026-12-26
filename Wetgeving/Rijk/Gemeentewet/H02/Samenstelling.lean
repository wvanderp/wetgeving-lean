import Wetgeving.Rijk.Gemeentewet.H01.Begripsbepalingen
import Wetgeving.Rijk.Kieswet.HB.Kiesrecht
import Wetgeving.Rijk.Grondwet.H07.Decentraal

/-!
# Gemeentewet, hoofdstuk II: de leden van de raad (art. 7, 8, 10–16, 27)

Bron: BWBR0005416, toestand 1 oktober 2026.
<https://wetten.overheid.nl/BWBR0005416/2026-10-01>

De onverenigbare betrekkingen van raadslid (art. 13), wethouder (art. 36b), burgemeester (art. 68) en rekenkamerlid (art. 81f en
81n) staan hier bij elkaar, zodat Lean ze kan vergelijken.
-/

namespace Wetgeving.Gemeentewet

/-! ## Art. 7 en 27: vertegenwoordiging zonder last -/

/-- Art. 7 en 27: de raad vertegenwoordigt "de gehele bevolking" en zijn leden stemmen "zonder last". Een opdracht van partij,
fractie of kiezer bindt dus niet: de stem van het lid telt zoals hij haar uitbrengt. -/
@[artikel "7", artikel "27"]
def art27_stem {S : Type} (eigenKeuze : S) (_opdracht : Option S) : S := eigenKeuze

/-! ## Art. 8: het aantal leden -/

/-- Art. 8 lid 1: de tabel: tot en met dit inwonertal bestaat de raad uit zoveel leden. Daarboven zijn het er 45. -/
@[artikel "8" 1]
def art8_lid1_tabel : List (Nat × Nat) :=
  [(3000, 9), (6000, 11), (10000, 13), (15000, 15), (20000, 17), (25000, 19), (30000, 21), (35000, 23), (40000, 25),
    (45000, 27), (50000, 29), (60000, 31), (70000, 33), (80000, 35), (100000, 37), (200000, 39)]

/-- Art. 8 lid 1: het aantal raadsleden bij dit inwonertal. -/
@[artikel "8" 1]
def art8_lid1_raadsleden (inwoners : Nat) : Nat :=
  ((art8_lid1_tabel.find? fun r => decide (inwoners ≤ r.1)).map (·.2)).getD 45

/-- Alle uitkomsten van art. 8. -/
theorem art8_lid1_uitkomst (n : Nat) :
    art8_lid1_raadsleden n ∈ [9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 45] := by
  unfold art8_lid1_raadsleden
  cases h : art8_lid1_tabel.find? (fun r => decide (n ≤ r.1)) with
  | none => simp
  | some r =>
    have hm := List.mem_of_find?_eq_some h
    simp only [art8_lid1_tabel, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide

/-- De raad heeft altijd een oneven aantal leden. Zijn alle leden er en stemt iedereen voor of tegen, dan kunnen de stemmen niet
staken (zie `art32_voltalligGeenStaking`). -/
theorem art8_oneven (n : Nat) : art8_lid1_raadsleden n % 2 = 1 := by
  have h := art8_lid1_uitkomst n
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega

/-- De grenzen sluiten op elkaar aan. Eén inwoner meer kan zes raadsleden schelen: tussen 39 en 45 zit geen stap. -/
example : art8_lid1_raadsleden 3000 = 9 ∧ art8_lid1_raadsleden 3001 = 11 ∧ art8_lid1_raadsleden 85000 = 37 ∧
    art8_lid1_raadsleden 200000 = 39 ∧ art8_lid1_raadsleden 200001 = 45 := by decide

/-- Art. 8 lid 2: groei of krimp werkt pas "bij de eerstvolgende periodieke verkiezing". -/
@[artikel "8" 2]
def art8_lid2_raadsleden (inwonersBijVorigeVerkiezing inwonersNu : Nat) (periodiekeVerkiezing : Bool) : Nat :=
  art8_lid1_raadsleden (if periodiekeVerkiezing then inwonersNu else inwonersBijVorigeVerkiezing)

/-! ## Art. 10 en 11: wie raadslid kan zijn -/

/-- Art. 10 lid 2: wie geen onderdaan van een EU-lidstaat is, heeft op `toelating` (de dag waarop de raad over de toelating beslist)
rechtmatig verblijf nodig (a) en was direct daarvoor vijf jaar onafgebroken ingezetene met een verblijfsrecht (b). De feiten in
`Kieswet.Persoon` gelden hier voor die dag. Verblijf op grond van de Wet toelating en uitzetting BES telt alleen voor onderdeel b,
en zit daarom in `onafgebrokenJaren`. -/
@[artikel "10" 2]
def art10_lid2_voldaan {G : Type} (p : Kieswet.Persoon G) (toelating : Datum) : Bool :=
  p.nederlander || p.unieburger ||
    ((p.verblijfVw toelating.nr || p.zetelverdrag) && decide (5 ≤ p.onafgebrokenJaren))

/-- Art. 10 lid 3: door andere staten uitgezonden diplomaten en hun niet-Nederlandse gezinsleden kunnen geen raadslid zijn. -/
@[artikel "10" 3]
def art10_lid3_uitgezonderd {G : Type} (p : Kieswet.Persoon G) : Bool := !p.nederlander && p.diplomaat

/-- Art. 10: de vereisten voor het raadslidmaatschap: ingezetene, achttien jaar, niet uitgesloten van het kiesrecht, en voor
niet-Nederlanders lid 2 en 3. -/
@[artikel "10" 1, artikel "10" 2, artikel "10" 3]
def art10_vereisten {G : Type} [DecidableEq G] (p : Kieswet.Persoon G) (gemeente : G) (toelating : Datum) : Bool :=
  p.woontIn (· == gemeente) && Datum.leeftijdBereikt p.geboren toelating 18 && !p.ontzet toelating &&
    art10_lid2_voldaan p toelating && !art10_lid3_uitgezonderd p

/-- Wie op dezelfde dag en met dezelfde feiten kiesrecht voor de raad heeft (art. B 3 Kieswet), voldoet ook aan art. 10. -/
theorem art10_volgtUitKiesrecht {G : Type} [DecidableEq G] (p : Kieswet.Persoon G) (g : G) (d : Datum)
    (h : Kieswet.art_B3_kiesgerechtigd (· == g) p ⟨d, d⟩ = true) : art10_vereisten p g d = true := by
  simp only [Kieswet.art_B3_kiesgerechtigd, Kieswet.Persoon.achttien, Kieswet.art_B3_lid2_voldaan, Kieswet.art_B3_lid2_a_verblijf,
    Kieswet.art_B3_lid3_uitgezonderd, Bool.and_eq_true] at h
  simp only [art10_vereisten, art10_lid2_voldaan, art10_lid3_uitgezonderd, Bool.and_eq_true]
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨⟨⟨⟨h1, h2⟩, h5⟩, by simpa [Bool.or_assoc] using h3⟩, h4⟩

/-- Wat art. 10 van iedereen vraagt, ook van een niet-Nederlander: ingezetene, achttien en niet uitgesloten. Dat dit binnen art. 130
Grondwet blijft, staat in `Samenhang/Grondwet.lean` (`art10_grondwet130`). -/
theorem art10_ondergrens {G : Type} [DecidableEq G] (p : Kieswet.Persoon G) (g : G) (d : Datum)
    (h : art10_vereisten p g d = true) :
    p.woontIn (· == g) = true ∧ Datum.leeftijdBereikt p.geboren d 18 = true ∧ p.ontzet d = false := by
  simp only [art10_vereisten, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2⟩

/-- Art. 11: wie sinds de laatste periodieke verkiezing wegens strijd met art. 15 van het lidmaatschap vervallen is verklaard, is
niet benoembaar op een tussentijds opengevallen plaats. Bij een volgende periodieke verkiezing wel. -/
@[artikel "11"]
def art11_benoembaar (tussentijds vervallenVerklaardArt15SindsVerkiezing : Bool) : Bool :=
  !(tussentijds && vervallenVerklaardArt15SindsVerkiezing)

/-! ## Art. 12: andere functies openbaar -/

/-- Art. 12: raadsleden maken hun andere functies openbaar: terstond, elektronisch én ter inzage op het gemeentehuis. -/
@[artikel "12" 1, artikel "12" 2]
def art12_voldaan (terstond elektronisch terInzage : Bool) : Bool := terstond && elektronisch && terInzage

/-! ## Art. 13: onverenigbare betrekkingen -/

/-- De ambten waarvoor de Gemeentewet een lijst van onverenigbare betrekkingen kent. -/
@[artikel "13", artikel "36b", artikel "68", artikel "81f"]
inductive Ambt where
  | raadslid | wethouder | burgemeester | rekenkamerlid
  deriving DecidableEq, Repr

/-- De betrekkingen uit art. 13 lid 1, 36b lid 1, 68 lid 1, 81f lid 1 en 81n. "Eigen" is in of van dezelfde gemeente. -/
@[artikel "13" 1, artikel "36b" 1, artikel "68" 1, artikel "81f" 1, artikel "81n"]
inductive Betrekking where
  | minister | staatssecretaris | lidRaadVanState | lidAlgemeneRekenkamer | nationaleOmbudsman | substituutOmbudsman
  | commissarisVanDeKoning | gedeputeerde | secretarisProvincie | griffierProvincie | lidRekenkamerProvincie
  | raadslid (eigen : Bool)
  | wethouder (eigen : Bool)
  | burgemeester (eigen : Bool)
  | lidRekenkamer
  /-- Ombudsman of lid van de ombudscommissie van art. 81p lid 1. -/
  | ombudsman
  /-- Lid van een commissie van de gemeente. -/
  | lidCommissie
  /-- Ambtenaar in dienst van de gemeente of uit anderen hoofde aan het gemeentebestuur ondergeschikt. -/
  | ambtenaar
  /-- Hetzelfde voor een ambtenaar van politie. -/
  | ambtenaarVanPolitie
  /-- Ambtenaar die niet in dienst of ondergeschikt is, maar wel "werkzaam ten behoeve van die gemeente". -/
  | ambtenaarTenBehoeveVan
  /-- Ambtenaar van Rijk of provincie met een taak in het toezicht op de gemeente. -/
  | ambtenaarToezichtGemeente
  /-- Functionaris die krachtens wet of AMvB het gemeentebestuur van advies dient. -/
  | wettelijkAdviseur
  | lidProvincialeStaten
  /-- Ambtenaar van een deelnemende provincie (art. 81n onder b). -/
  | ambtenaarProvincie
  | ambtenaarToezichtProvincie
  | wettelijkAdviseurProvincie
  /-- Lid van het algemeen bestuur van een deelnemend waterschap (art. 81n onder a). -/
  | lidWaterschapsbestuur
  /-- Ambtenaar van een deelnemend waterschap (art. 81n onder b). -/
  | ambtenaarWaterschap
  | ambtenaarToezichtWaterschap
  | wettelijkAdviseurWaterschap
  /-- Ambtenaar van de burgerlijke stand. -/
  | ambtenaarBurgerlijkeStand
  /-- Vrijwilliger of ander persoon die niet bij wijze van beroep, maar uit een wettelijke verplichting hulpdiensten verricht. -/
  | vrijwilligeHulpverlener
  deriving DecidableEq, Repr

/-- De betrekkingen die in alle vier lijsten staan. -/
def onverenigbaarAltijd : Betrekking → Bool
  | .minister | .staatssecretaris | .lidRaadVanState | .lidAlgemeneRekenkamer | .nationaleOmbudsman | .substituutOmbudsman
  | .commissarisVanDeKoning | .gedeputeerde | .secretarisProvincie | .griffierProvincie | .ombudsman | .ambtenaar => true
  | _ => false

/-- Art. 13 lid 1 en 3, 36b lid 1 en 3, 68 en 81f: is de betrekking onverenigbaar met het ambt? De uitzonderingen voor de ambtenaar van
de burgerlijke stand en de vrijwillige hulpverlener zitten erin; die voor een raadslid dat wethouder wordt, staat in
`art13_lid2_magBeide`. Interpretatiekeuze: "lid van de rekenkamer" en "ombudsman" zijn die van de eigen gemeente; de tekst zegt dat niet
uitdrukkelijk. -/
@[artikel "13" 1, artikel "13" 3, artikel "36b" 1, artikel "36b" 3, artikel "68" 1, artikel "68" 2, artikel "81f" 1, artikel "81f" 2]
def onverenigbaar (a : Ambt) (b : Betrekking) : Bool :=
  onverenigbaarAltijd b || match a, b with
    | .raadslid, .burgemeester _ | .raadslid, .wethouder _ | .raadslid, .lidRekenkamer | .raadslid, .ambtenaarVanPolitie
    | .raadslid, .ambtenaarTenBehoeveVan => true
    | .wethouder, .lidRekenkamerProvincie | .wethouder, .raadslid _ | .wethouder, .burgemeester _ | .wethouder, .lidRekenkamer
    | .wethouder, .ambtenaarToezichtGemeente | .wethouder, .wettelijkAdviseur => true
    | .burgemeester, .lidRekenkamerProvincie | .burgemeester, .raadslid _ | .burgemeester, .wethouder _
    | .burgemeester, .lidRekenkamer | .burgemeester, .ambtenaarVanPolitie | .burgemeester, .ambtenaarToezichtGemeente
    | .burgemeester, .wettelijkAdviseur | .burgemeester, .vrijwilligeHulpverlener => true
    | .rekenkamerlid, .raadslid eigen | .rekenkamerlid, .burgemeester eigen | .rekenkamerlid, .wethouder eigen => eigen
    | .rekenkamerlid, .lidCommissie | .rekenkamerlid, .ambtenaarVanPolitie | .rekenkamerlid, .ambtenaarToezichtGemeente
    | .rekenkamerlid, .wettelijkAdviseur => true
    | _, _ => false

/-- Welke betrekking iemand met dit ambt in de eigen gemeente heeft. -/
def Ambt.alsBetrekking : Ambt → Betrekking
  | .raadslid => .raadslid true
  | .wethouder => .wethouder true
  | .burgemeester => .burgemeester true
  | .rekenkamerlid => .lidRekenkamer

/-- De vier lijsten kloppen met elkaar: sluit het ene ambt het andere uit, dan ook omgekeerd. Geen twee ambten gaan samen. -/
theorem onverenigbaar_symmetrisch (a b : Ambt) :
    onverenigbaar a b.alsBetrekking = onverenigbaar b a.alsBetrekking ∧
      (a ≠ b → onverenigbaar a b.alsBetrekking = true) := by
  cases a <;> cases b <;> decide

/-- Verschillen tussen de lijsten. Een raadslid mag wel, een wethouder of burgemeester niet in de provinciale rekenkamer. Een
wethouder mag volgens de letter van art. 36b ambtenaar van politie zijn die aan het gemeentebestuur ondergeschikt is, een raadslid of
burgemeester niet. Alleen voor de burgemeester ontbreekt de uitzondering voor vrijwillige hulpverleners, zoals bij de brandweer. -/
theorem onverenigbaar_verschillen :
    onverenigbaar .raadslid .lidRekenkamerProvincie = false ∧ onverenigbaar .wethouder .lidRekenkamerProvincie = true ∧
    onverenigbaar .rekenkamerlid .lidRekenkamerProvincie = false ∧
    onverenigbaar .wethouder .ambtenaarVanPolitie = false ∧ onverenigbaar .raadslid .ambtenaarVanPolitie = true ∧
    onverenigbaar .wethouder .vrijwilligeHulpverlener = false ∧ onverenigbaar .burgemeester .vrijwilligeHulpverlener = true := by
  decide

/-- Art. 13 lid 2 en 36b lid 2: waarom iemand tijdelijk raadslid én wethouder in dezelfde gemeente kan zijn. -/
@[artikel "13" 2, artikel "36b" 2]
inductive Samenloop where
  /-- Onder a: van de dag van de stemming tot het aftreden van de wethouders (art. 42 lid 1). -/
  | naVerkiezing (dagVanStemmingBereikt oudeWethoudersAfgetreden : Bool)
  /-- Onder b: van de benoeming tot wethouder tot er een opvolger in de raad is of vaststaat dat er geen komt. -/
  | benoemdTotWethouder (opvolgerOnherroepelijkGoedgekeurd geenOpvolger : Bool)
  deriving DecidableEq, Repr

/-- Art. 13 lid 2 en 36b lid 2: raadslid en wethouder tegelijk. Onder b werkt het ontslag uit de raad net als in art. X 6 Kieswet. -/
@[artikel "13" 2, artikel "36b" 2]
def art13_lid2_magBeide (zelfdeGemeente : Bool) (s : Samenloop) : Bool :=
  zelfdeGemeente && match s with
    | .naVerkiezing gestemd afgetreden => gestemd && !afgetreden
    | .benoemdTotWethouder goedgekeurd geen => !goedgekeurd && !geen

vereist Kieswet art "X 6" voor art13_lid2_magBeide omdat "wie ontslag neemt, blijft lid tot zijn opvolger is goedgekeurd"

vereist WetNationaleOmbudsman art "9" lid 1 voor onverenigbaar omdat "de substituut-ombudsman"

/-! ## Art. 14: de eed -/

/-- Hoe iemand de eed aflegt (art. 14, 41a, 65, 81g en 81s). -/
@[artikel "14", artikel "41a", artikel "65", artikel "81g", artikel "81s"]
structure Eed where
  /-- De eed, of de verklaring en belofte. Beide volstaan. -/
  metReligieuzeSlotformule : Bool
  /-- Lid 2: in het Fries. Ook dat volstaat, in elke gemeente. -/
  fries : Bool := false
  /-- Zuivering: geen giften of beloften om benoemd te worden of om iets te doen of te laten. -/
  zuivering : Bool
  /-- Trouw aan de Grondwet, de wetten nakomen en de plichten naar eer en geweten vervullen. -/
  trouw : Bool
  /-- In de vergadering van de raad. -/
  inRaadsvergadering : Bool
  /-- In handen van degene die de wet aanwijst. -/
  inJuisteHanden : Bool
  deriving DecidableEq, Repr

/-- Art. 14 lid 1 en 2, 41a, 65, 81g en 81s: de eed is geldig afgelegd. Taal en vorm maken niet uit. -/
@[artikel "14" 1, artikel "14" 2, artikel "41a" 1, artikel "41a" 2, artikel "65" 1, artikel "65" 2, artikel "81g" 1, artikel "81g" 2,
  artikel "81s" 1, artikel "81s" 2]
def Eed.geldig (e : Eed) : Bool := e.zuivering && e.trouw && e.inRaadsvergadering && e.inJuisteHanden

/-- In wiens handen de eed wordt afgelegd. -/
inductive Eedafnemer where
  | voorzitterVanDeRaad | commissarisVanDeKoning
  deriving DecidableEq, Repr

/-- Art. 14 lid 1, 41a lid 1, 65 lid 1 en 81g lid 1: raadsleden, wethouders en rekenkamerleden in handen van de voorzitter, de
burgemeester in handen van de commissaris. -/
@[artikel "14" 1, artikel "41a" 1, artikel "65" 1, artikel "81g" 1]
def Ambt.eedAfnemer : Ambt → Eedafnemer
  | .burgemeester => .commissarisVanDeKoning
  | _ => .voorzitterVanDeRaad

/-- Art. 14 lid 1, 41a lid 1, 81g lid 1: "Alvorens hun functie te kunnen uitoefenen." Voor de burgemeester ontbreken die woorden in
art. 65; hij is dus al in functie voordat hij de eed aflegt. -/
@[artikel "14" 1, artikel "41a" 1, artikel "65" 1, artikel "81g" 1]
def Ambt.magUitoefenen (a : Ambt) (eed : Option Eed) : Bool := a == .burgemeester || eed.any (·.geldig)

/-- **Zonder eed kan alleen de burgemeester aan het werk.** Hij is ook de enige die haar niet bij de voorzitter van de raad aflegt: dat is hij zelf. -/
theorem Ambt.zonderEed (a : Ambt) : a.magUitoefenen none = true ↔ a.eedAfnemer = .commissarisVanDeKoning := by cases a <;> decide

/-! ## Art. 15: verboden handelingen -/

/-- Art. 15 lid 1 onder d: de overeenkomsten waaraan een raadslid niet rechtstreeks of middellijk mag meedoen. -/
@[artikel "15" 1]
inductive Art15_Overeenkomst where
  /-- 1e: werk aannemen ten behoeve van de gemeente. -/
  | aannemenVanWerk
  /-- 2e: betaald werk buiten dienstbetrekking. -/
  | werkBuitenDienstbetrekking
  /-- 3e: roerende zaken leveren "anders dan om niet". -/
  | leverenRoerend (omNiet : Bool)
  /-- 4e: roerende zaken aan de gemeente verhuren. -/
  | verhurenRoerend
  /-- 5e: betwiste vorderingen op de gemeente verwerven. -/
  | betwisteVordering
  /-- 6e: onroerende zaken van de gemeente verwerven, "onderhands". -/
  | verwervenOnroerend (onderhands : Bool)
  /-- 7e: van de gemeente huren of pachten, "onderhands". -/
  | hurenOfPachten (onderhands : Bool)
  | andere
  deriving DecidableEq, Repr

/-- Wat een raadslid doet (art. 15 lid 1). -/
@[artikel "15" 1]
inductive Art15_Handeling where
  /-- a: advocaat of adviseur in een geschil, voor de gemeente of voor haar wederpartij. -/
  | advocaatOfAdviseurInGeschil
  /-- b: gemachtigde in een geschil; alleen voor de wederpartij verboden. -/
  | gemachtigdeInGeschil (voorWederpartij : Bool)
  /-- c: voor derden bemiddelen bij een overeenkomst van onderdeel d. -/
  | vertegenwoordigtDerdeBij (o : Art15_Overeenkomst)
  /-- c onder 2e: voor derden bemiddelen bij het leveren van onroerende zaken aan de gemeente. -/
  | vertegenwoordigtDerdeBijLeveringOnroerend
  /-- d: zelf, rechtstreeks of middellijk, een overeenkomst aangaan. -/
  | gaatAan (o : Art15_Overeenkomst)
  deriving DecidableEq, Repr

/-- Art. 15 lid 1 onder d: is dit een van de genoemde overeenkomsten? -/
@[artikel "15" 1]
def Art15_Overeenkomst.genoemd : Art15_Overeenkomst → Bool
  | .leverenRoerend omNiet => !omNiet
  | .verwervenOnroerend o | .hurenOfPachten o => o
  | .andere => false
  | _ => true

/-- Art. 15 lid 1 en 2: verboden, tenzij er ontheffing is. Ontheffing kan alleen voor onderdeel d. -/
@[artikel "15" 1, artikel "15" 2]
def art15_verboden (h : Art15_Handeling) (ontheffing : Bool) : Bool :=
  match h with
  | .advocaatOfAdviseurInGeschil | .vertegenwoordigtDerdeBijLeveringOnroerend => true
  | .gemachtigdeInGeschil w => w
  | .vertegenwoordigtDerdeBij o => o.genoemd
  | .gaatAan o => o.genoemd && !ontheffing

/-- Voor eigen zaken kan ontheffing helpen, voor dezelfde overeenkomst namens een ander nooit. En een raadslid mag zelf zijn huis aan
de gemeente verkopen, maar een buurman daarbij niet vertegenwoordigen: onroerende zaken leveren staat alleen onder c. -/
theorem art15_strengerVoorDerden (o : Art15_Overeenkomst) :
    art15_verboden (.gaatAan o) true = false ∧
      art15_verboden (.vertegenwoordigtDerdeBij o) true = o.genoemd ∧
      art15_verboden .vertegenwoordigtDerdeBijLeveringOnroerend true = true := ⟨by simp [art15_verboden], rfl, rfl⟩

/-- Art. 15 lid 2, 41c lid 1, 69 lid 1, 81h en 101: wie ontheffing van onderdeel d verleent. Alleen voor de burgemeester is dat de
commissaris van de Koning. -/
@[artikel "15" 2, artikel "41c" 1, artikel "69" 1, artikel "81h", artikel "101"]
inductive Ontheffer where
  | gedeputeerdeStaten | commissarisVanDeKoning
  deriving DecidableEq, Repr

/-- Voor wie art. 15 lid 1 en 2 geldt, rechtstreeks of overeenkomstig. -/
@[artikel "15" 1, artikel "41c" 1, artikel "69" 1, artikel "81h", artikel "101"]
inductive Art15_Persoon where
  | ambt (a : Ambt)
  /-- Art. 101. -/
  | secretaris | griffier
  deriving DecidableEq, Repr

@[inherit_doc Ontheffer, artikel "15" 2, artikel "41c" 1, artikel "69" 1, artikel "81h", artikel "101"]
def Art15_Persoon.ontheffer : Art15_Persoon → Ontheffer
  | .ambt .burgemeester => .commissarisVanDeKoning
  | _ => .gedeputeerdeStaten

/-- Art. 15 lid 3, 41c lid 2 en 69 lid 2: voor wie de raad een gedragscode moet vaststellen. Voor de rekenkamer niet: art. 81h verklaart
alleen lid 1 en 2 van toepassing. -/
@[artikel "15" 3, artikel "41c" 2, artikel "69" 2]
def Ambt.gedragscodeDoorRaad : Ambt → Bool
  | .rekenkamerlid => false
  | _ => true

/-- Art. 16: het reglement van orde van de raad stelt de raad zelf vast. -/
@[artikel "16"]
def art16_vaststeller : Orgaan := .raad

end Wetgeving.Gemeentewet
