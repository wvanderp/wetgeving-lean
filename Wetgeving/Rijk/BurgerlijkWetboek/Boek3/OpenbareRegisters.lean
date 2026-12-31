import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Goederen
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek1.Verzet

/-!
# Burgerlijk Wetboek Boek 3, titel 1, afdeling 2: de openbare registers (art. 3:16–3:31)

Bron: BWBR0005291, toestand 1 juli 2025 (`BWBR0005291_2025-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0005291/2025-07-01>

De rangorde (art. 3:21) en de bescherming van wie op de registers afgaat (art. 3:24–3:26). `Inschrijving.gaatVoor` is ook te gebruiken bij hypotheek en beslag. Hoe de registers worden gehouden, regelt de Kadasterwet
(art. 3:16 lid 2). Termijnen van dagen, weken en drie maanden schuiven door de Algemene termijnenwet zo nodig op.
-/

namespace Wetgeving.BurgerlijkWetboek

open Wetgeving.Kalender (maandenLater)

/-! ## Wat kan worden ingeschreven (art. 3:16 en 3:17) -/

/-- Een rechterlijke uitspraak over de rechtstoestand van een registergoed of de bevoegdheid erover te beschikken, met wat erbij wordt overgelegd (art. 3:17 lid 1 onder e). -/
@[artikel "3:17" 1]
structure RegisterUitspraak where
  uitgesproken : Dag
  uitvoerbaarBijVoorraad : Bool := false
  /-- De griffier verklaart dat er geen gewoon rechtsmiddel meer openstaat. -/
  griffierGeenMiddelOpen : Bool := false
  /-- De dag waarop de griffier verklaart dat hem niet van het instellen van een gewoon rechtsmiddel is gebleken. -/
  griffierNietGebleken : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 3:17 lid 1 onder e: drie wegen, elk genoeg. De laatste verklaring telt pas "drie maanden na de uitspraak". Leeskeuze: zij kan op de dag waarop de drie maanden vol zijn, ook al is dat meestal nog de laatste dag voor hoger beroep. Andere lezing:
pas de dag erna. -/
@[artikel "3:17" 1]
def RegisterUitspraak.inschrijfbaar (u : RegisterUitspraak) : Bool :=
  u.uitvoerbaarBijVoorraad || u.griffierGeenMiddelOpen || u.griffierNietGebleken.any fun d => decide (maandenLater u.uitgesproken 3 ≤ d)

/-- **Een vonnis komt niet vanzelf in het register**: het moet uitvoerbaar bij voorraad zijn, of de griffier moet iets verklaren. Van een vonnis van 2 maart 2026 kan hij pas op 2 juni verklaren dat hem van geen rechtsmiddel is gebleken. -/
theorem art3_17_uitspraak : let u : RegisterUitspraak := { uitgesproken := Datum.nr ⟨2026, 3, 2⟩ }
    u.inschrijfbaar = false ∧ { u with uitvoerbaarBijVoorraad := true }.inschrijfbaar = true ∧ { u with griffierGeenMiddelOpen := true }.inschrijfbaar = true ∧
    { u with griffierNietGebleken := some (Datum.nr ⟨2026, 6, 1⟩) }.inschrijfbaar = false ∧ { u with griffierNietGebleken := some (Datum.nr ⟨2026, 6, 2⟩) }.inschrijfbaar = true := by decide +kernel

/-- Feiten die voor de rechtstoestand van een registergoed van belang zijn (art. 3:16 lid 1 en 3:17). -/
@[artikel "3:16" 1, artikel "3:17" 1, artikel "3:17" 2]
inductive InschrijfbaarFeit where
  /-- a -/
  | rechtshandeling
  /-- b -/
  | erfopvolging
  /-- c: de voorwaarde uit een rechtshandeling is vervuld; `ingeschreven`: die rechtshandeling staat in het register. -/
  | voorwaardeVervuld (ingeschreven : Bool)
  /-- c: het onzekere tijdstip uit een tijdsbepaling bij een rechtshandeling is verschenen; `ingeschreven`: als hiervoor. -/
  | tijdstipVerschenen (ingeschreven : Bool)
  /-- c: de dood van een vruchtgebruiker van een registergoed. -/
  | doodVruchtgebruiker
  /-- d -/
  | reglementMedegerechtigden
  /-- e -/
  | uitspraak (u : RegisterUitspraak)
  /-- e, slot: een rechtsmiddel tegen zo'n uitspraak. -/
  | rechtsmiddelTegenUitspraak
  /-- f -/
  | instellingRechtsvordering
  /-- g -/
  | beslag
  /-- h -/
  | naamsverandering
  /-- i -/
  | verjaring
  /-- j -/
  | wijzigingIngeschrevenBeschikking
  /-- k -/
  | aanlegOfVerwijderingNet
  /-- Lid 2: huur, pacht en andere feiten die alleen persoonlijke rechten geven. -/
  | persoonlijkRecht
  deriving DecidableEq, Repr

/-- Art. 3:17: kan het feit worden ingeschreven? Een andere wet kan inschrijving ook mogelijk maken (lid 1, aanhef); voor persoonlijke rechten is zo'n bepaling altijd nodig (lid 2). Leeskeuze: een rechtsmiddel is altijd in te schrijven;
de voorwaarde achter "mits" geldt alleen voor de uitspraak zelf. -/
@[artikel "3:17" 1, artikel "3:17" 2]
def InschrijfbaarFeit.inschrijfbaar (f : InschrijfbaarFeit) (bijzondereBepaling : Bool) : Bool := bijzondereBepaling || match f with
  | .persoonlijkRecht => false
  | .uitspraak u => u.inschrijfbaar
  | .voorwaardeVervuld ingeschreven | .tijdstipVerschenen ingeschreven => ingeschreven
  | _ => true

/-- **De vervulling van een voorwaarde kan het register niet in als de voorwaarde er zelf niet in staat.** De dood van een vruchtgebruiker kan er altijd in, en hoger beroep ook als het vonnis er nog niet in kan. -/
theorem art3_17_voorwaarde (i : Bool) (d : Dag) : (InschrijfbaarFeit.voorwaardeVervuld i).inschrijfbaar false = i ∧ (InschrijfbaarFeit.tijdstipVerschenen i).inschrijfbaar false = i ∧ InschrijfbaarFeit.doodVruchtgebruiker.inschrijfbaar false = true ∧
    (InschrijfbaarFeit.uitspraak { uitgesproken := d }).inschrijfbaar false = false ∧ InschrijfbaarFeit.rechtsmiddelTegenUitspraak.inschrijfbaar false = true := ⟨rfl, rfl, rfl, rfl, rfl⟩

vereist Kadasterwet voor InschrijfbaarFeit.inschrijfbaar omdat "art. 3:16 lid 2: welke registers er zijn en hoe een inschrijving wordt verkregen"
attribute [artikel "3:16" 2] InschrijfbaarFeit.inschrijfbaar

/-! ## Aanbieden, inschrijven en weigeren (art. 3:18–3:20) -/

/-- Een aanbieding van stukken (art. 3:18), met de drie eisen van art. 3:19 lid 1. Het tijdstip telt in minuten. -/
@[artikel "3:18", artikel "3:19" 1]
structure Aanbieding where
  dag : Dag
  /-- Minuten na middernacht, zie `klok`. -/
  minuut : Nat
  /-- De voor de inschrijving nodige stukken zijn aangeboden. -/
  nodigeStukkenAangeboden : Bool
  /-- De aangeboden stukken voldoen aan de wettelijke eisen. -/
  stukkenVoldoen : Bool
  /-- De andere wettelijke vereisten voor inschrijving zijn vervuld. -/
  andereVereistenVervuld : Bool
  deriving DecidableEq, Repr

/-- Dag en minuut als één getal, zodat tijdstippen te vergelijken zijn. -/
def Aanbieding.tijdstip (a : Aanbieding) : Nat := a.dag * 1440 + a.minuut

/-- Het bewijs van ontvangst (art. 3:18). -/
@[artikel "3:18"]
structure Ontvangstbewijs where
  aardStukken : List String
  dag : Dag
  uur : Nat
  minuut : Nat
  deriving DecidableEq, Repr

/-- Art. 3:18: wat de bewaarder de aanbieder geeft, ook als hij de inschrijving daarna weigert. -/
@[artikel "3:18"]
def Aanbieding.ontvangstbewijs (a : Aanbieding) (aardStukken : List String) : Ontvangstbewijs := { aardStukken, dag := a.dag, uur := a.minuut / 60, minuut := a.minuut % 60 }

/-- **Met het ontvangstbewijs kan de aanbieder zijn plaats in de rij bewijzen**: dag, uur en minuut geven precies het tijdstip dat voor de rang telt. -/
theorem art3_18_bewijst (a : Aanbieding) (s : List String) : let b := a.ontvangstbewijs s
    b.dag * 1440 + (b.uur * 60 + b.minuut) = a.tijdstip ∧ b.aardStukken = s := by
  have h : a.minuut / 60 * 60 + a.minuut % 60 = a.minuut := by omega
  exact ⟨congrArg (a.dag * 1440 + ·) h, rfl⟩

/-- Een bedenking van de bewaarder: aan welke eis van art. 3:19 lid 1 niet is voldaan (art. 3:20 lid 1). -/
@[artikel "3:19" 1, artikel "3:20" 1]
inductive Bedenking where
  | nodigStukOntbreekt
  | stukVoldoetNiet
  | anderVereisteOntbreekt
  deriving DecidableEq, Repr

@[artikel "3:19" 1, artikel "3:20" 1]
def Aanbieding.bedenkingen (a : Aanbieding) : List Bedenking :=
  (if a.nodigeStukkenAangeboden then [] else [.nodigStukOntbreekt]) ++ (if a.stukkenVoldoen then [] else [.stukVoldoetNiet]) ++ (if a.andereVereistenVervuld then [] else [.anderVereisteOntbreekt])

/-- Art. 3:19 lid 1 en 3:20 lid 1: de bewaarder schrijft terstond in als aan de drie eisen is voldaan, en weigert anders; hij heeft daarin geen keuze. -/
@[artikel "3:19" 1, artikel "3:20" 1]
def Aanbieding.inschrijven (a : Aanbieding) : Bool := a.nodigeStukkenAangeboden && a.stukkenVoldoen && a.andereVereistenVervuld

/-- Art. 3:20 lid 1, tweede zin: wat bij een weigering in het register van voorlopige aantekeningen komt: het tijdstip van de aanbieding en de bedenkingen. -/
@[artikel "3:20" 1]
def Aanbieding.voorlopigeAantekening (a : Aanbieding) : Option (Nat × List Bedenking) := if a.inschrijven then none else some (a.tijdstip, a.bedenkingen)

/-- **De bewaarder kan niet weigeren zonder te zeggen waarom**: elke weigering wordt geboekt met ten minste één bedenking, en zonder bedenking moet hij inschrijven. -/
theorem art3_20_lid1_bedenking (a : Aanbieding) : (a.inschrijven = true ↔ a.bedenkingen = []) ∧ (a.inschrijven = false → a.voorlopigeAantekening = some (a.tijdstip, a.bedenkingen) ∧ a.bedenkingen ≠ []) := by
  obtain ⟨d, m, x, y, z⟩ := a
  cases x <;> cases y <;> cases z <;> simp [Aanbieding.inschrijven, Aanbieding.bedenkingen, Aanbieding.voorlopigeAantekening]

/-- Art. 3:19 lid 2: het tijdstip van inschrijving is dat van de aanbieding, niet dat van de verwerking. -/
@[artikel "3:19" 2]
def Aanbieding.inschrijvingstijdstip (a : Aanbieding) : Option Nat := if a.inschrijven then some a.tijdstip else none

/-- Hoe de bewaarder de inschrijving bevestigt (art. 3:19 lid 3). -/
@[artikel "3:19" 3]
inductive Inschrijvingsbevestiging where
  | aantekeningOpOntvangstbewijs
  | mededeling
  deriving DecidableEq, Repr

/-- Art. 3:19 lid 3: alleen op verlangen van de aanbieder en na een verrichte inschrijving. `mededelingVoorgeschreven`: het is een geval waarvoor de regels van art. 3:16 lid 2 een mededeling aanwijzen. -/
@[artikel "3:19" 3]
def Aanbieding.bevestiging (a : Aanbieding) (verlangd mededelingVoorgeschreven : Bool) : Option Inschrijvingsbevestiging :=
  if a.inschrijven && verlangd then some (if mededelingVoorgeschreven then .mededeling else .aantekeningOpOntvangstbewijs) else none

/-- **Wie niets vraagt, hoort niets**, ook niet dat zijn stuk is ingeschreven. -/
theorem art3_19_lid3_opVerlangen (a : Aanbieding) (m : Bool) (h : a.inschrijven = true) : a.bevestiging false m = none ∧ a.bevestiging true false = some .aantekeningOpOntvangstbewijs ∧ a.bevestiging true true = some .mededeling := by
  simp [Aanbieding.bevestiging, h]

/-- Vermoedens die de bewaarder mag melden (art. 3:19 lid 4). -/
@[artikel "3:19" 4]
inductive BewaarderVermoeden where
  | kenmerkenKloppenNiet
  | verrichtDoorOnbevoegde
  /-- Onverenigbaar met een andere rechtshandeling waarvan de nodige stukken ook zijn aangeboden. -/
  | onverenigbaarMetAndereAanbieding
  deriving DecidableEq, Repr

/-- Wie de bewaarder zou kunnen inlichten (art. 3:19 lid 4). -/
@[artikel "3:19" 4]
inductive InTeLichten where
  | aanbieder
  | andereBelanghebbende
  | buitenstaander
  deriving DecidableEq, Repr

/-- Art. 3:19 lid 4: mag de bewaarder deze persoon opmerkzaam maken? Alleen bij een van de drie vermoedens; hij is bevoegd, niet verplicht. -/
@[artikel "3:19" 4]
def InTeLichten.magWaarschuwen (wie : InTeLichten) (vermoeden : Option BewaarderVermoeden) : Bool := vermoeden.isSome && wie != .buitenstaander

/-- **Wie vermoedt dat een onbevoegde verkoopt, mag de eigenaar waarschuwen maar moet toch inschrijven**: een vermoeden van art. 3:19 lid 4 is geen bedenking waarop de bewaarder mag weigeren. Zonder vermoeden mag hij ook niet waarschuwen. -/
theorem art3_19_lid4_geenWeigering (a : Aanbieding) (v : BewaarderVermoeden) (h1 : a.nodigeStukkenAangeboden = true) (h2 : a.stukkenVoldoen = true) (h3 : a.andereVereistenVervuld = true) :
    InTeLichten.aanbieder.magWaarschuwen (some v) = true ∧ InTeLichten.andereBelanghebbende.magWaarschuwen (some v) = true ∧ InTeLichten.buitenstaander.magWaarschuwen (some v) = false ∧ InTeLichten.andereBelanghebbende.magWaarschuwen none = false ∧
      a.inschrijven = true ∧ a.voorlopigeAantekening = none := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩ <;> simp [Aanbieding.voorlopigeAantekening, Aanbieding.inschrijven, h1, h2, h3]

/-- Art. 3:20 lid 2: beveelt de voorzieningenrechter in kort geding de inschrijving alsnog? Als de aanbieding aan de eisen voldeed, dus ten onrechte is geweigerd, en een belanghebbende het vordert. Hij kan anderen laten oproepen, en de gewone
rechter blijft ook bevoegd. -/
@[artikel "3:20" 2]
def Aanbieding.bevelInKortGeding (a : Aanbieding) (geweigerd gevorderdDoorBelanghebbende : Bool) : Bool := geweigerd && gevorderdDoorBelanghebbende && a.inschrijven

/-- Art. 3:20 lid 2, slot, en lid 3: moet de bewaarder na het bevel terstond inschrijven? Zodra de eiser het opnieuw verzoekt. Het bevel is van rechtswege uitvoerbaar bij voorraad, zodat een rechtsmiddel niets uitstelt. -/
@[artikel "3:20" 2, artikel "3:20" 3]
def art3_20_lid3_moetInschrijven (bevel opnieuwVerzochtDoorEiser _rechtsmiddelIngesteld : Bool) : Bool := bevel && opnieuwVerzochtDoorEiser

/-- **Na het bevel is de eiser weer aan zet**: vraagt hij niet opnieuw om inschrijving, dan gebeurt er niets. Hoger beroep houdt de inschrijving niet tegen. Was de weigering terecht, dan komt er geen bevel. -/
theorem art3_20_opnieuwVragen (a : Aanbieding) (r v : Bool) (h : a.inschrijven = true) : art3_20_lid3_moetInschrijven (a.bevelInKortGeding true true) true r = true ∧ art3_20_lid3_moetInschrijven (a.bevelInKortGeding true true) false r = false ∧
    ({ a with stukkenVoldoen := false }).bevelInKortGeding true v = false := by
  simp [art3_20_lid3_moetInschrijven, Aanbieding.bevelInKortGeding, h]; simp [Aanbieding.inschrijven]

/-- Hoe een geweigerde inschrijving er op een hernieuwde aanbieding toch komt (art. 3:20 lid 4). -/
@[artikel "3:20" 4]
inductive Hernieuwing where
  /-- Eerste zin: dagvaarding in kort geding en daarna een bevel; `eersteAanleg`: het bevel is in eerste aanleg gegeven. -/
  | naBevel (dagvaarding bevel : Dag) (eersteAanleg : Bool)
  /-- Tweede zin: de bewaarder schrijft op de dag `inschrijving` alsnog in, zonder of tijdens een kort geding in eerste aanleg. -/
  | alsnog (dagvaarding : Option Dag) (inschrijving : Dag) (gedingLooptNog : Bool)
  deriving DecidableEq, Repr

/-- Niet vóór `vanaf` en uiterlijk `n` weken erna. -/
private def binnenWeken (vanaf : Dag) (n : Nat) (op : Dag) : Bool := decide (vanaf ≤ op) && (AlgemeneTermijnenwet.einddag vanaf (.weken n)).any (op ≤ ·)

/-- Art. 3:20 lid 4: telt de inschrijving vanaf de oorspronkelijke aanbieding? Zij moet dan zijn verkregen op een hernieuwde aanbieding van dezelfde stukken: binnen een week na een bevel in eerste aanleg, met een dagvaarding binnen twee weken na de
oorspronkelijke aanbieding, of doordat de bewaarder binnen twee weken alsnog overgaat. -/
@[artikel "3:20" 4]
def Hernieuwing.werktTerug (h : Hernieuwing) (oorspronkelijk hernieuwd : Dag) (zelfdeStukken : Bool) : Bool := zelfdeStukken && match h with
  | .naBevel dv bevel eersteAanleg => eersteAanleg && binnenWeken oorspronkelijk 2 dv && decide (dv ≤ bevel) && binnenWeken bevel 1 hernieuwd
  | .alsnog dv op loopt => decide (oorspronkelijk ≤ hernieuwd) && decide (hernieuwd ≤ op) && (binnenWeken oorspronkelijk 2 op || (loopt && dv.any fun d => binnenWeken oorspronkelijk 2 d && binnenWeken d 2 op))

/-- Art. 3:20 lid 4, gevolg: het tijdstip waarop de inschrijving geacht wordt te zijn geschied: dat van de oorspronkelijke aanbieding, of anders gewoon dat van de hernieuwde (art. 3:19 lid 2). -/
@[artikel "3:19" 2, artikel "3:20" 4]
def Hernieuwing.inschrijvingstijdstip (h : Hernieuwing) (oorspronkelijk hernieuwd : Aanbieding) (zelfdeStukken : Bool) : Option Nat :=
  hernieuwd.inschrijvingstijdstip.map fun t => if h.werktTerug oorspronkelijk.dag hernieuwd.dag zelfdeStukken then oorspronkelijk.tijdstip else t

/-- Art. 3:20 lid 5: een feit dat alleen uit een voorlopige aantekening blijkt, geldt als niet kenbaar uit de registers, tenzij de inschrijving terugwerkt. -/
@[artikel "3:20" 5]
def art3_20_lid5_kenbaar (alleenVoorlopig werktTerug : Bool) : Bool := !alleenVoorlopig || werktTerug

/-- Drie weken wachten met dagvaarden kost de rang, ook als de weigering onterecht was: aangeboden op 1 maart 2024, gedagvaard op 22 maart, bevel op 2 april en de volgende dag opnieuw aangeboden. -/
theorem art3_20_teLaat : let o := Datum.nr ⟨2024, 3, 1⟩; let bevel := Datum.nr ⟨2024, 4, 2⟩; let na := Datum.nr ⟨2024, 4, 3⟩
    (Hernieuwing.naBevel (Datum.nr ⟨2024, 3, 22⟩) bevel true).werktTerug o na true = false ∧ (Hernieuwing.naBevel (Datum.nr ⟨2024, 3, 15⟩) bevel true).werktTerug o na true = true := by decide +kernel

/-- **Alleen een bevel in eerste aanleg redt de rang, en alleen als daarna opnieuw is aangeboden.** Een bevel van het hof, een aanbieding van vóór het bevel of andere stukken helpen niet. -/
theorem art3_20_lid4_eersteAanleg (dv bevel o na : Dag) (z : Bool) : (Hernieuwing.naBevel dv bevel false).werktTerug o na z = false ∧ (na < bevel → (Hernieuwing.naBevel dv bevel true).werktTerug o na z = false) ∧
    (dv < o → (Hernieuwing.naBevel dv bevel true).werktTerug o na z = false) ∧ (Hernieuwing.naBevel dv bevel true).werktTerug o na false = false := by
  refine ⟨by simp [Hernieuwing.werktTerug], fun h => ?_, fun h => ?_, rfl⟩ <;> simp [Hernieuwing.werktTerug, binnenWeken, Nat.not_le.2 h]

/-- De bewaarder bedenkt zich: aangeboden op 1 maart 2024. Tot en met 15 maart telt de oude datum zonder geding. Gedagvaard op 14 maart kan het nog tot en met 28 maart, zolang het geding in eerste aanleg loopt. -/
theorem art3_20_lid4_alsnog : let o := Datum.nr ⟨2024, 3, 1⟩; let dv := some (Datum.nr ⟨2024, 3, 14⟩)
    let telt (d : Option Dag) (op : Dag) (l : Bool) := (Hernieuwing.alsnog d op l).werktTerug o op true
    telt none (Datum.nr ⟨2024, 3, 15⟩) false = true ∧ telt none (Datum.nr ⟨2024, 3, 18⟩) false = false ∧ telt dv (Datum.nr ⟨2024, 3, 28⟩) true = true ∧ telt dv (Datum.nr ⟨2024, 3, 28⟩) false = false ∧ telt dv (Datum.nr ⟨2024, 4, 2⟩) true = false := by decide +kernel

/-- De grenzen van lid 4, aangeboden op 1 maart 2024. Dagvaarding, bevel en hernieuwde aanbieding op één dag kan, en ook opnieuw aanbieden op de dag van de weigering. Zonder dagvaarding, of met een van na 15 maart, helpt een lopend geding niet
meer. -/
theorem art3_20_lid4_grenzen : let o := Datum.nr ⟨2024, 3, 1⟩; let dv := Datum.nr ⟨2024, 3, 14⟩; let laat := Datum.nr ⟨2024, 3, 20⟩
    (Hernieuwing.naBevel dv dv true).werktTerug o dv true = true ∧ (Hernieuwing.alsnog none o false).werktTerug o o true = true ∧
    (Hernieuwing.alsnog none laat true).werktTerug o laat true = false ∧ (Hernieuwing.alsnog (some laat) laat true).werktTerug o laat true = false := by decide +kernel

/-- Hoe het kort geding tegen de bewaarder in eerste aanleg ervoor staat (art. 3:20 lid 4 en 6). -/
@[artikel "3:20" 6]
inductive Weigeringsgeding where
  | geen
  | loopt (dagvaarding : Dag)
  /-- `hernieuwd`: de dag waarop dezelfde stukken na het bevel opnieuw zijn aangeboden, als dat al is gebeurd. -/
  | bevolen (dagvaarding bevel : Dag) (hernieuwd : Option Dag)
  | afgewezen
  deriving DecidableEq, Repr

/-- Art. 3:20 lid 6: kan op dag `op` nog aan de voorwaarden van lid 4 worden voldaan? Na een bevel moet de aanbieding binnen een week zijn gedaan; de inschrijving zelf mag later komen. -/
@[artikel "3:20" 6]
def Weigeringsgeding.kanNogTerugwerken (g : Weigeringsgeding) (oorspronkelijk op : Dag) : Bool := binnenWeken oorspronkelijk 2 op || match g with
  | .geen | .afgewezen => false
  | .loopt dv => binnenWeken oorspronkelijk 2 dv
  | .bevolen dv bevel hernieuwd => binnenWeken oorspronkelijk 2 dv && (binnenWeken bevel 1 op || hernieuwd.any fun h => decide (h ≤ op) && binnenWeken bevel 1 h)

/-- Art. 3:20 lid 6: haalt de bewaarder de voorlopige aantekening door? Zodra hem een van twee dingen is gebleken: lid 4 kan niet meer worden vervuld, of de inschrijving is alsnog met het oude tijdstip verricht. -/
@[artikel "3:20" 6]
def Weigeringsgeding.aantekeningDoorhalen (g : Weigeringsgeding) (oorspronkelijk op : Dag) (alsnogMetOudTijdstip geblekenAanBewaarder : Bool) : Bool :=
  geblekenAanBewaarder && (alsnogMetOudTijdstip || !g.kanNogTerugwerken oorspronkelijk op)

/-- **De aantekening blijft staan zolang de rang nog te redden is**: is op tijd opnieuw aangeboden, dan blijft zij tot de inschrijving er staat, hoe lang de bewaarder daar ook over doet. -/
theorem art3_20_lid6_nietTeVroeg (dv bevel o na op : Dag) (h : (Hernieuwing.naBevel dv bevel true).werktTerug o na true = true) (hop : na ≤ op) (b : Bool) :
    (Weigeringsgeding.bevolen dv bevel (some na)).aantekeningDoorhalen o op false b = false ∧ (Weigeringsgeding.bevolen dv bevel (some na)).aantekeningDoorhalen o op true true = true := by
  simp only [Hernieuwing.werktTerug, Bool.true_and, Bool.and_eq_true] at h
  simp [Weigeringsgeding.aantekeningDoorhalen, Weigeringsgeding.kanNogTerugwerken, h.1.1, h.2, hop]

/-- Bevel van 2 april 2024, stand op 12 april: opnieuw aangeboden op 3 april, dan blijft de aantekening staan. Is dat niet of pas op 10 april gebeurd, dan gaat zij eruit. -/
theorem art3_20_lid6_naBevel : let o := Datum.nr ⟨2024, 3, 1⟩; let op := Datum.nr ⟨2024, 4, 12⟩
    let g (h : Option Dag) := Weigeringsgeding.bevolen (Datum.nr ⟨2024, 3, 15⟩) (Datum.nr ⟨2024, 4, 2⟩) h
    (g (some (Datum.nr ⟨2024, 4, 3⟩))).aantekeningDoorhalen o op false true = false ∧ (g none).aantekeningDoorhalen o op false true = true ∧
    (g (some (Datum.nr ⟨2024, 4, 10⟩))).aantekeningDoorhalen o op false true = true := by decide +kernel

/-- Aangeboden op 1 maart 2024 en geweigerd: zonder dagvaarding gaat de aantekening er na 15 maart uit, met een lopend geding niet, en na een afwijzing in eerste aanleg wel. -/
theorem art3_20_lid6_verlopen : let o := Datum.nr ⟨2024, 3, 1⟩; let op := Datum.nr ⟨2024, 3, 18⟩
    Weigeringsgeding.geen.aantekeningDoorhalen o (Datum.nr ⟨2024, 3, 15⟩) false true = false ∧ Weigeringsgeding.geen.aantekeningDoorhalen o op false true = true ∧
    (Weigeringsgeding.loopt (Datum.nr ⟨2024, 3, 14⟩)).aantekeningDoorhalen o op false true = false ∧ Weigeringsgeding.afgewezen.aantekeningDoorhalen o op false true = true := by decide +kernel

/-- Een te laat begonnen geding redt de aantekening niet: aangeboden op 1 maart 2024 en pas op 20 maart gedagvaard. -/
theorem art3_20_lid6_teLaatGedagvaard :
    (Weigeringsgeding.loopt (Datum.nr ⟨2024, 3, 20⟩)).aantekeningDoorhalen (Datum.nr ⟨2024, 3, 1⟩) (Datum.nr ⟨2024, 3, 21⟩) false true = true := by decide +kernel

/-! ## Rangorde (art. 3:21 en 3:22) -/

/-- Een verrichte inschrijving met de akte waarop zij rust. -/
@[artikel "3:21" 1, artikel "3:21" 2]
structure Inschrijving where
  /-- Dag en minuut, zie `Aanbieding.tijdstip`. -/
  tijdstip : Nat
  akteDag : Dag
  /-- Een notariële akte of verklaring. -/
  notarieel : Bool := true
  /-- Het tijdstip waarop de akte die dag is opgemaakt; `none`: niet bekend. -/
  akteMinuut : Option Nat := none
  deriving DecidableEq, Repr

/-- Art. 3:21: gaat `a` voor `b`? Eerst telt het tijdstip van inschrijving (lid 1). Bij hetzelfde tijdstip beslist lid 2 alleen als de inschrijvingen zouden leiden tot onderling onverenigbare rechten van verschillende personen: dan telt de dag van de
akte en op dezelfde dag, bij notariële akten, het tijdstip daarvan. `none`: deze regels beslissen het niet. Een andere wet kan een andere rangorde geven, zoals art. 3:261 en 3:262. -/
@[artikel "3:21" 1, artikel "3:21" 2]
def Inschrijving.gaatVoor (a b : Inschrijving) (onverenigbaar verschillendePersonen : Bool) : Option Bool :=
  if a.tijdstip != b.tijdstip then some (decide (a.tijdstip < b.tijdstip))
  else if !(onverenigbaar && verschillendePersonen) then none
  else if a.akteDag != b.akteDag then some (decide (a.akteDag < b.akteDag))
  else if a.notarieel && b.notarieel then match a.akteMinuut, b.akteMinuut with
    | some m, some n => if m != n then some (decide (m < n)) else none
    | _, _ => none
  else none

/-- Zij kunnen niet allebei voorgaan. -/
theorem Inschrijving.gaatVoor_asymmetrisch (a b : Inschrijving) (o v : Bool) (h : a.gaatVoor b o v = some true) : b.gaatVoor a o v = some false := by
  obtain ⟨t, d, n, m⟩ := a
  obtain ⟨t', d', n', m'⟩ := b
  simp only [gaatVoor] at *
  by_cases ht : t = t'
  · subst ht
    cases o <;> cases v <;> simp at h ⊢
    by_cases hd : d = d'
    · subst hd
      cases n <;> cases n' <;> cases m <;> cases m' <;> simp at h ⊢
      omega
    · simp [hd, Ne.symm hd] at h ⊢; exact Nat.le_of_lt h
  · simp [ht, Ne.symm ht] at h ⊢; exact Nat.le_of_lt h

/-- **Twee beslagen op dezelfde minuut hebben soms geen rangorde**: zijn de stukken van dezelfde dag en is er één niet notarieel, dan zwijgt art. 3:21 lid 2. Ook als van een akte het tijdstip niet bekend is, volgt er geen rang uit. -/
theorem art3_21_gat (t d : Nat) (m n : Option Nat) (b o v : Bool) : Inschrijving.gaatVoor ⟨t, d, false, m⟩ ⟨t, d, b, n⟩ o v = none ∧ Inschrijving.gaatVoor ⟨t, d, true, none⟩ ⟨t, d, b, n⟩ o v = none := by
  cases o <;> cases v <;> cases b <;> simp [Inschrijving.gaatVoor]

/-- **Van twee notariële akten van dezelfde dag gaat de vroegste voor** (art. 3:21 lid 2 onder b); zijn zij op dezelfde minuut opgemaakt, dan is er geen rang. -/
theorem art3_21_lid2_vroegsteAkte (t d m n : Nat) (h : m < n) : Inschrijving.gaatVoor ⟨t, d, true, some m⟩ ⟨t, d, true, some n⟩ true true = some true ∧
    Inschrijving.gaatVoor ⟨t, d, true, some m⟩ ⟨t, d, true, some m⟩ true true = none := by
  simp [Inschrijving.gaatVoor, h, Nat.ne_of_lt h]

/-- **De oudste akte wint alleen als er iets te winnen valt**: komen twee stukken op dezelfde minuut binnen en zijn de rechten te verenigen, of van dezelfde persoon, dan geeft de dag van de akte geen voorrang. -/
theorem art3_21_lid2_verenigbaar (t d d' : Nat) (x : Bool) (h : d < d') : Inschrijving.gaatVoor ⟨t, d, true, none⟩ ⟨t, d', true, none⟩ true true = some true ∧ Inschrijving.gaatVoor ⟨t, d, true, none⟩ ⟨t, d', true, none⟩ false x = none ∧
    Inschrijving.gaatVoor ⟨t, d, true, none⟩ ⟨t, d', true, none⟩ x false = none := by
  cases x <;> simp [Inschrijving.gaatVoor, h, Nat.ne_of_lt h]

/-- Een aanbieding die tot inschrijving leidt, met het tijdstip van art. 3:19 lid 2 als plaats in de rangorde. -/
@[artikel "3:19" 2, artikel "3:21" 1]
def Aanbieding.alsInschrijving (a : Aanbieding) (akteDag : Dag) : Option Inschrijving := a.inschrijvingstijdstip.map fun tijdstip => { tijdstip, akteDag }

/-- **Wie zijn stukken een minuut eerder aanbiedt, gaat voor, ook met een jongere akte en ook als de bewaarder ze pas later verwerkt.** Een aanbieding die niet aan de eisen voldoet, krijgt geen plaats, hoe vroeg zij ook kwam. -/
theorem art3_19_lid2_minuut (a b c : Aanbieding) (d d' : Dag) (o v : Bool) (ha : a.inschrijven = true) (hb : b.inschrijven = true) (hd : a.dag = b.dag) (hm : a.minuut + 1 = b.minuut) (hc : c.inschrijven = false) :
    (∃ i j, a.alsInschrijving d = some i ∧ b.alsInschrijving d' = some j ∧ i.gaatVoor j o v = some true) ∧ c.alsInschrijving d = none := by
  refine ⟨⟨{ tijdstip := a.tijdstip, akteDag := d }, { tijdstip := b.tijdstip, akteDag := d' }, by simp [Aanbieding.alsInschrijving, Aanbieding.inschrijvingstijdstip, ha],
    by simp [Aanbieding.alsInschrijving, Aanbieding.inschrijvingstijdstip, hb], ?_⟩, by simp [Aanbieding.alsInschrijving, Aanbieding.inschrijvingstijdstip, hc]⟩
  have h : a.tijdstip < b.tijdstip := by simp only [Aanbieding.tijdstip, hd]; omega
  simp [Inschrijving.gaatVoor, h, Nat.ne_of_lt h]

/-- **Een onterechte weigering kost de rang niet**: werkt de inschrijving terug, dan gaat zij voor op wie tussen de weigering en de hernieuwde aanbieding inschreef. Werkt zij niet terug, dan gaat de ander voor. -/
theorem art3_20_lid4_rang (h : Hernieuwing) (oud nieuw : Aanbieding) (ander : Inschrijving) (d : Dag) (z o v : Bool) (hn : nieuw.inschrijven = true) (h1 : oud.tijdstip < ander.tijdstip) (h2 : ander.tijdstip < nieuw.tijdstip) :
    ∃ t, h.inschrijvingstijdstip oud nieuw z = some t ∧ Inschrijving.gaatVoor { tijdstip := t, akteDag := d } ander o v = some (h.werktTerug oud.dag nieuw.dag z) := by
  cases hw : h.werktTerug oud.dag nieuw.dag z
  · exact ⟨nieuw.tijdstip, by simp [Hernieuwing.inschrijvingstijdstip, Aanbieding.inschrijvingstijdstip, hn, hw], by simp [Inschrijving.gaatVoor, Nat.ne_of_gt h2, Nat.le_of_lt h2]⟩
  · exact ⟨oud.tijdstip, by simp [Hernieuwing.inschrijvingstijdstip, Aanbieding.inschrijvingstijdstip, hn, hw], by simp [Inschrijving.gaatVoor, Nat.ne_of_lt h1, h1]⟩

/-- Art. 3:22: na inschrijving is een beroep op een fout in de formaliteiten van die inschrijving niet meer mogelijk. Gebreken in de rechtshandeling zelf blijven aan te voeren. -/
@[artikel "3:22"]
def art3_22_betwistbaar (ingeschreven alleenFormaliteit : Bool) : Bool := !(ingeschreven && alleenFormaliteit)

/-- **Inschrijving dekt alleen de fout in de vorm van die inschrijving**: een gebrek in de koop of de akte zelf blijft aan te voeren, en vóór de inschrijving telt ook de vormfout. -/
theorem art3_22_vormfout (b : Bool) : art3_22_betwistbaar true true = false ∧ art3_22_betwistbaar true false = true ∧ art3_22_betwistbaar false b = true := ⟨rfl, rfl, rfl⟩

/-! ## Afgaan op het register (art. 3:23–3:26) -/

/-- Art. 3:23: de goede trouw van een verkrijger van een registergoed. Wat uit het register blijkt, moet hij kennen; anders gelden de gewone regels van art. 3:11. -/
@[artikel "3:23"]
def art3_23_teGoederTrouw (w : Wetenschap) (feitBlijktUitRegister : Bool) : Bool := w.teGoederTrouw && !feitBlijktUitRegister

/-- **Een koper hoeft een geweigerd stuk niet te kennen, tenzij de inschrijving later terugwerkt** (art. 3:20 lid 5 en 3:23). Staat het feit gewoon in het register, dan helpt onbekendheid nooit. -/
theorem art3_20_lid5_goedeTrouw (w : Wetenschap) (t : Bool) (h : w.teGoederTrouw = true) : art3_23_teGoederTrouw w (art3_20_lid5_kenbaar true t) = !t ∧ art3_23_teGoederTrouw w (art3_20_lid5_kenbaar false t) = false := by
  simp [art3_23_teGoederTrouw, art3_20_lid5_kenbaar, h]

/-- Wie zich op art. 3:24, 3:25 of 3:26 beroept. -/
@[artikel "3:24" 1, artikel "3:25", artikel "3:26"]
structure Registerverkrijger where
  /-- Hij verkreeg onder bijzondere titel, zoals door koop, en niet als erfgenaam. -/
  bijzondereTitel : Bool
  /-- De rechtshandeling waardoor hij verkreeg, is ingeschreven. -/
  ingeschreven : Bool
  /-- Hij kende het verzwegen feit (art. 3:24) of de onjuistheid (art. 3:25 en 3:26). -/
  kende : Bool
  deriving DecidableEq, Repr

/-- Kan hij bescherming aan de registers ontlenen? -/
@[artikel "3:24" 1, artikel "3:25", artikel "3:26"]
def Registerverkrijger.komtInAanmerking (v : Registerverkrijger) : Bool := v.bijzondereTitel && v.ingeschreven && !v.kende

/-- Feiten die niet in het register stonden toen de verkrijger inschreef (art. 3:24). -/
@[artikel "3:24" 1, artikel "3:24" 2, artikel "3:24" 3]
inductive VerzwegenFeit where
  /-- Lid 2 a: naar zijn aard voor de burgerlijke stand, het huwelijksgoederen- of het boedelregister. -/
  | persoonlijkeStaat
  /-- Lid 2 b: ondercuratelestelling of opheffing; `inEigenRegister`: ingeschreven in het curatele- en bewindregister. -/
  | curatele (inEigenRegister : Bool)
  /-- Lid 2 c: een uitspraak over faillissement, surseance of schuldsanering; `inEigenRegister`: ingeschreven in het register daarvoor. -/
  | insolventie (inEigenRegister : Bool)
  /-- Lid 2 d. -/
  | aanvaardingOfVerwerping
  /-- Lid 2 e. -/
  | verjaring
  /-- Lid 3: erfopvolging of testament, met de dag van overlijden en de latere inschrijving. -/
  | erfopvolging (overlijden : Dag) (alsnogIngeschreven : Option Dag)
  /-- Elk ander inschrijfbaar feit. -/
  | anderInschrijfbaar
  /-- Een feit dat niet kan worden ingeschreven, zoals huur. -/
  | nietInschrijfbaar
  deriving DecidableEq, Repr

/-- Art. 3:24: kan het niet-ingeschreven feit aan de verkrijger worden tegengeworpen? In beginsel niet aan wie onder bijzondere titel verkreeg, zijn verkrijging inschreef en het feit niet kende. Bij de uitzonderingen van lid 2 en 3 en bij
niet-inschrijfbare feiten geldt de bescherming niet. Erfopvolging valt binnen drie maanden na de dood nog met terugwerking in te schrijven (lid 3). -/
@[artikel "3:24" 1, artikel "3:24" 2, artikel "3:24" 3]
def art3_24_tegenwerpbaar (f : VerzwegenFeit) (v : Registerverkrijger) : Bool := !v.komtInAanmerking || match f with
  | .anderInschrijfbaar => false
  | .curatele inRegister | .insolventie inRegister => inRegister
  | .erfopvolging dood alsnog => alsnog.any fun d => decide (dood ≤ d) && (AlgemeneTermijnenwet.einddag dood (.maanden 3)).any (d ≤ ·)
  | _ => true

/-- **Wie de erfopvolging nooit laat inschrijven, verliest van de koper** die er niet van wist; op de sterfdag zelf inschrijven kan al (art. 3:24 lid 3). -/
theorem art3_24_lid3_nooitIngeschreven (dood : Dag) : art3_24_tegenwerpbaar (.erfopvolging dood none) ⟨true, true, false⟩ = false ∧
    art3_24_tegenwerpbaar (.erfopvolging (Datum.nr ⟨2024, 3, 1⟩) (some (Datum.nr ⟨2024, 3, 1⟩))) ⟨true, true, false⟩ = true := by
  refine ⟨rfl, by decide +kernel⟩

/-- Wat een feit van art. 3:17 inhoudt, voor zover art. 3:24 lid 2 en 3 daarop letten: dezelfde soort uitspraak of rechtshandeling kan er wel of niet onder vallen. -/
@[artikel "3:24" 2, artikel "3:24" 3]
inductive Feitinhoud where
  /-- Lid 2 a: naar zijn aard voor de burgerlijke stand, zoals een andere geslachtsnaam of een echtscheiding. -/
  | burgerlijkeStand
  /-- Lid 2 a: naar zijn aard voor het huwelijksgoederenregister, zoals huwelijkse voorwaarden. -/
  | huwelijksgoederenregister
  /-- Lid 2 a: naar zijn aard voor het boedelregister, zoals de benoeming van een vereffenaar. -/
  | boedelregister
  /-- Lid 2 b. -/
  | curatele (inEigenRegister : Bool)
  /-- Lid 2 c. -/
  | insolventie (inEigenRegister : Bool)
  /-- Lid 2 d. -/
  | aanvaardingOfVerwerping
  /-- Lid 3: een erfopvolging of uiterste wil; `alsnogIngeschreven`: de dag waarop dat later toch gebeurde. -/
  | nalatenschap (overlijden : Dag) (alsnogIngeschreven : Option Dag)
  /-- Iets anders, zoals een hypotheek of de nieuwe naam van een bv. -/
  | overig
  deriving DecidableEq, Repr

/-- Als wat voor verzwegen feit een feit van art. 3:17 geldt als het niet is ingeschreven. De dood van een vruchtgebruiker hoort altijd in de burgerlijke stand en verjaring valt altijd onder lid 2 e; bij de andere feiten beslist de inhoud. -/
@[artikel "3:17" 2, artikel "3:24" 1, artikel "3:24" 2, artikel "3:24" 3]
def InschrijfbaarFeit.verzwegen (f : InschrijfbaarFeit) (bijzondereBepaling : Bool) (inhoud : Feitinhoud) : VerzwegenFeit :=
  if !f.inschrijfbaar bijzondereBepaling then .nietInschrijfbaar else match f, inhoud with
    | .verjaring, _ => .verjaring
    | .doodVruchtgebruiker, _ | _, .burgerlijkeStand | _, .huwelijksgoederenregister | _, .boedelregister => .persoonlijkeStaat
    | _, .curatele r => .curatele r
    | _, .insolventie r => .insolventie r
    | _, .aanvaardingOfVerwerping => .aanvaardingOfVerwerping
    | _, .nalatenschap dood alsnog => .erfopvolging dood alsnog
    | _, .overig => .anderInschrijfbaar

/-- **Is de vruchtgebruiker dood, dan hoeft dat niet in het register te staan om tegen de koper te werken**: de dood hoort in de burgerlijke stand. Hetzelfde geldt voor een andere geslachtsnaam en voor huwelijkse voorwaarden, maar niet voor de nieuwe
naam van een bv. Een faillissement of curatele werkt als het in het eigen register staat (`u` is een uitspraak die ingeschreven had kunnen worden). -/
theorem art3_24_lid2_doodVruchtgebruiker (v : Registerverkrijger) (hv : v.komtInAanmerking = true) (i : Feitinhoud) (u : RegisterUitspraak) (hu : u.inschrijfbaar = true) (r : Bool) :
    art3_24_tegenwerpbaar (InschrijfbaarFeit.doodVruchtgebruiker.verzwegen false i) v = true ∧ art3_24_tegenwerpbaar (InschrijfbaarFeit.naamsverandering.verzwegen false .burgerlijkeStand) v = true ∧
    art3_24_tegenwerpbaar (InschrijfbaarFeit.rechtshandeling.verzwegen false .huwelijksgoederenregister) v = true ∧ art3_24_tegenwerpbaar (InschrijfbaarFeit.naamsverandering.verzwegen false .overig) v = false ∧
    art3_24_tegenwerpbaar ((InschrijfbaarFeit.uitspraak u).verzwegen false (.insolventie r)) v = r ∧ art3_24_tegenwerpbaar ((InschrijfbaarFeit.uitspraak u).verzwegen false (.curatele r)) v = r := by
  simp [art3_24_tegenwerpbaar, InschrijfbaarFeit.verzwegen, InschrijfbaarFeit.inschrijfbaar, hv, hu]

/-- **Een koper ziet de huurder niet in het register staan en moet hem toch dulden**: huur is niet inschrijfbaar, dus art. 3:24 beschermt hem daar niet tegen, ook niet als hij van niets wist. Tegen een verzwegen hypotheek of beslag doet het dat wel. -/
theorem art3_17_huur (v : Registerverkrijger) (h : v.komtInAanmerking = true) : InschrijfbaarFeit.persoonlijkRecht.inschrijfbaar false = false ∧ art3_24_tegenwerpbaar (InschrijfbaarFeit.persoonlijkRecht.verzwegen false .overig) v = true ∧
    art3_24_tegenwerpbaar (InschrijfbaarFeit.rechtshandeling.verzwegen false .overig) v = false ∧ art3_24_tegenwerpbaar (InschrijfbaarFeit.beslag.verzwegen false .overig) v = false := by
  simp [art3_24_tegenwerpbaar, InschrijfbaarFeit.verzwegen, InschrijfbaarFeit.inschrijfbaar, h]

/-- **Een erfgenaam kan zich niet op het register beroepen, en een koper die zelf niet inschreef ook niet.** -/
theorem art3_24_bijzondereTitel (f : VerzwegenFeit) (b k : Bool) : art3_24_tegenwerpbaar f ⟨false, b, k⟩ = true ∧ art3_24_tegenwerpbaar f ⟨b, false, k⟩ = true := by
  cases b <;> simp [art3_24_tegenwerpbaar, Registerverkrijger.komtInAanmerking]

/-- **Wie het feit alleen had moeten kennen, is hier beschermd**: art. 3:24 lid 1 noemt alleen "kende". Art. 3:11 stelt behoren te weten gelijk met weten, maar dat geldt voor goede trouw, en dat woord staat hier niet.
`feit` stond niet in het register en was wel in te schrijven. -/
theorem art3_24_behoordeTeKennen (w : Wetenschap) (h : w.behoordeTeKennen = true) (hk : w.kende = false) :
    w.teGoederTrouw = false ∧ art3_24_tegenwerpbaar .anderInschrijfbaar ⟨true, true, w.kende⟩ = false := by
  simp [Wetenschap.teGoederTrouw, h, hk, art3_24_tegenwerpbaar, Registerverkrijger.komtInAanmerking]

/-- **Verkrijgende verjaring blijft buiten het register en werkt toch tegen de koper.** Wie een strook grond koopt waarop de buurman al door verjaring eigenaar is, verliest haar. -/
theorem art3_24_verjaring (v : Registerverkrijger) (i : Feitinhoud) : art3_24_tegenwerpbaar (InschrijfbaarFeit.verjaring.verzwegen false i) v = true := by simp [art3_24_tegenwerpbaar, InschrijfbaarFeit.verzwegen, InschrijfbaarFeit.inschrijfbaar]

/-- **De koper moet ook het curatele- en het insolventieregister nakijken, maar alleen op wat erin staat.** Staat de curatele, het faillissement of de schuldsanering daar niet in, dan is de onwetende koper beschermd. -/
theorem art3_24_lid2_eigenRegister (r : Bool) : art3_24_tegenwerpbaar (.curatele r) ⟨true, true, false⟩ = r ∧ art3_24_tegenwerpbaar (.insolventie r) ⟨true, true, false⟩ = r := by cases r <;> decide

/-- De verborgen erfgenaam heeft drie maanden: overlijden 1 december 2023, ingeschreven op 1 maart 2024 is op tijd, 4 maart te laat. -/
theorem art3_24_erfgenaam : let na (d : Dag) := InschrijfbaarFeit.erfopvolging.verzwegen false (.nalatenschap (Datum.nr ⟨2023, 12, 1⟩) (some d))
    art3_24_tegenwerpbaar (na (Datum.nr ⟨2024, 3, 1⟩)) ⟨true, true, false⟩ = true ∧ art3_24_tegenwerpbaar (na (Datum.nr ⟨2024, 3, 4⟩)) ⟨true, true, false⟩ = false := by decide +kernel

/-- Een feit dat verkeerd in het register stond toen de verkrijger inschreef, en wie zich daarop tegenover hem wil beroepen (art. 3:25 en 3:26). -/
@[artikel "3:25", artikel "3:26"]
structure OnjuisteInschrijving where
  /-- Art. 3:25: ingeschreven krachtens een authentieke akte waarin een ambtenaar het feit met kracht van authenticiteit vaststelde. -/
  authentiekVastgesteld : Bool
  /-- Art. 3:26: wie zich op de onjuistheid beroept, had redelijkerwijs voor een juist register kunnen zorgen. -/
  konZorgenVoorOvereenstemming : Bool
  verkrijger : Registerverkrijger
  /-- De mogelijkheid van de fout bleek uit het register zelf. -/
  mogelijkheidBleekUitRegister : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:25 en 3:26: kan de onjuistheid aan de verkrijger worden tegengeworpen? -/
@[artikel "3:25", artikel "3:26"]
def OnjuisteInschrijving.tegenwerpbaar (o : OnjuisteInschrijving) : Bool :=
  !o.verkrijger.komtInAanmerking || o.mogelijkheidBleekUitRegister || !(o.authentiekVastgesteld || o.konZorgenVoorOvereenstemming)

/-- **Ook een fout in het register helpt alleen wie onder bijzondere titel verkreeg en inschreef**, en niet wie de fout kende of in het register had kunnen zien. -/
theorem art3_25_26_verkrijger (a z b k : Bool) : (OnjuisteInschrijving.mk a z ⟨false, b, k⟩ false).tegenwerpbaar = true ∧ (OnjuisteInschrijving.mk a z ⟨b, false, k⟩ false).tegenwerpbaar = true ∧ (OnjuisteInschrijving.mk a z ⟨b, k, true⟩ false).tegenwerpbaar = true ∧
    (OnjuisteInschrijving.mk a z ⟨true, true, false⟩ true).tegenwerpbaar = true ∧ (OnjuisteInschrijving.mk a z ⟨true, true, false⟩ false).tegenwerpbaar = !(a || z) := by
  cases a <;> cases z <;> cases b <;> cases k <;> decide

/-! ## Verklaring van recht, waardeloosheid en aansprakelijkheid (art. 3:27–3:31) -/

/-- Art. 3:27 lid 1: is iedereen goed gedagvaard? Alle belanghebbenden bij openbare oproeping, en daarnaast ieder die als rechthebbende of beslaglegger op het goed is ingeschreven bij name. -/
@[artikel "3:27" 1]
def art3_27_lid1_gedagvaard (openbareOproeping : Bool) (ingeschrevenen bijName : List String) : Bool := openbareOproeping && ingeschrevenen.all (bijName.contains ·)

/-- **Een oproep in de Staatscourant is niet genoeg als de bank in het register staat**, en alleen de bank aanschrijven ook niet. -/
theorem art3_27_lid1_bank : art3_27_lid1_gedagvaard true ["bank"] [] = false ∧ art3_27_lid1_gedagvaard false ["bank"] ["bank"] = false ∧ art3_27_lid1_gedagvaard true ["bank"] ["bank"] = true ∧ art3_27_lid1_gedagvaard true [] [] = true := by decide

/-- Wat de rechter kan doen voordat hij toewijst (art. 3:27 lid 1 en 4 en 3:29 lid 2). -/
@[artikel "3:27" 1, artikel "3:27" 4, artikel "3:29" 2]
inductive Voorzorg where
  /-- Lid 4: aankondigingen in binnen- of buitenlandse dagbladen, met een inhoud die hij vaststelt. -/
  | dagbladaankondiging (buitenlands herhaald : Bool)
  | andereMaatregel
  | bewijsopdracht
  deriving DecidableEq, Repr

/-- Art. 3:27 lid 1 en 3:29 lid 2: mag de rechter dit bevelen? Voordat hij toewijst, als hij het nuttig oordeelt voor rechthebbenden die misschien niet zijn verschenen. De soort maatregel is vrij. -/
@[artikel "3:27" 1, artikel "3:27" 4, artikel "3:29" 2]
def Voorzorg.magBevolen (_v : Voorzorg) (alToegewezen nuttigVoorNietVerschenenen : Bool) : Bool := !alToegewezen && nuttigVoorNietVerschenenen

/-- **Ook als niemand tegenspreekt, kan de rechter bewijs vragen**, of een advertentie in een buitenlandse krant, maar alleen voor zijn beslissing. -/
theorem art3_27_voorzorg (v : Voorzorg) (n : Bool) : v.magBevolen false true = true ∧ v.magBevolen true n = false ∧ v.magBevolen false false = false := ⟨rfl, rfl, rfl⟩

/-- Hoe iets openbaar is bekendgemaakt (art. 3:27 lid 4 met art. 54 lid 2 Rv). -/
@[artikel "3:27" 4]
structure Openbaarmaking where
  betekendAanParket : Bool
  /-- Een uittreksel in de Staatscourant, met naam en kantooradres van de deurwaarder of advocaat. -/
  uittrekselStaatscourant : Bool
  deriving DecidableEq, Repr

/-- Art. 3:27 lid 4, eerste zin: is de openbare oproeping van lid 1 goed gedaan? -/
@[artikel "3:27" 4]
def Openbaarmaking.oproepingVoldoet (o : Openbaarmaking) : Bool := o.betekendAanParket && o.uittrekselStaatscourant

/-- Art. 3:27 lid 4, tweede zin: is het openbaar exploot van lid 2 goed gedaan? Op dezelfde wijze, tenzij de rechter maatregelen voorschreef; `voorschriftNageleefd`: `none` als hij niets voorschreef. -/
@[artikel "3:27" 4]
def Openbaarmaking.exploitVoldoet (o : Openbaarmaking) (voorschriftNageleefd : Option Bool) : Bool := voorschriftNageleefd.getD o.oproepingVoldoet

/-- **Schrijft de rechter een andere weg voor, dan telt die voor de betekening van het vonnis**, niet voor de oproeping waarmee het geding begon. -/
theorem art3_27_lid4_anders (o : Openbaarmaking) : o.exploitVoldoet none = o.oproepingVoldoet ∧ o.exploitVoldoet (some false) = false ∧ Openbaarmaking.exploitVoldoet ⟨false, false⟩ (some true) = true ∧ Openbaarmaking.oproepingVoldoet ⟨true, false⟩ = false ∧
    Openbaarmaking.oproepingVoldoet ⟨false, true⟩ = false := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Wat er met een belanghebbende gebeurt in het geding van art. 3:27, waarin iemand tegen iedereen laat vaststellen dat hij een recht heeft. -/
@[artikel "3:27" 1, artikel "3:27" 2, artikel "3:27" 3]
inductive Belanghebbende where
  | verschenen
  /-- Stond ingeschreven, is bij name gedagvaard en kwam niet. -/
  | bijNameNietVerschenen
  /-- Stond niet ingeschreven, is alleen openbaar opgeroepen en kwam niet. -/
  | openbaarOpgeroepen
  deriving DecidableEq, Repr

/-- Art. 3:27 lid 2 en 3:29 lid 3, laatste zin: cassatie staat alleen open voor wie verscheen. -/
@[artikel "3:27" 2, artikel "3:29" 3]
def Belanghebbende.cassatie (b : Belanghebbende) : Bool := b == .verschenen

/-- Een rechtsmiddel tegen een vonnis over een registergoed. -/
@[artikel "3:27" 2, artikel "3:29" 3]
inductive Vonnismiddel where
  | verzet | hogerBeroep | cassatie
  deriving DecidableEq, Repr

/-- Art. 3:27 lid 2: staat dit middel tegen het vonnis open? Verzet nooit. Hoger beroep volgens de gewone regels, maar zonder art. 335 Rv, zodat ook wie verstek liet gaan in beroep kan. Cassatie volgens de gewone regels, en alleen voor wie verscheen. -/
@[artikel "3:27" 2]
def Belanghebbende.staatOpen (b : Belanghebbende) (appel : WetboekVanBurgerlijkeRechtsvordering.Appel) (cassatieberoep : WetboekVanBurgerlijkeRechtsvordering.Cassatieberoep) : Vonnismiddel → Bool
  | .verzet => false
  | .hogerBeroep => { appel with verstekGedaagde := false }.staatOpen
  | .cassatie => b.cassatie && cassatieberoep.staatOpen

/-- **Wie wegbleef, kan hier niet in verzet maar wel in hoger beroep; gewoonlijk is het andersom** (art. 143 en 335 Rv). -/
theorem art3_27_lid2_omgekeerd (b : Belanghebbende) (a : WetboekVanBurgerlijkeRechtsvordering.Appel) (c : WetboekVanBurgerlijkeRechtsvordering.Cassatieberoep) (op : Dag) (hv : a.verstekGedaagde = true) (hz : a.art140MetZekerheid = false)
    (ha : { a with verstekGedaagde := false }.staatOpen = true) : a.staatOpen = false ∧ b.staatOpen a c .hogerBeroep = true ∧ WetboekVanBurgerlijkeRechtsvordering.Verzet.kan { verstekGedaagde := true } op = true ∧ b.staatOpen a c .verzet = false ∧
      Belanghebbende.bijNameNietVerschenen.staatOpen a c .cassatie = false := by
  refine ⟨?_, ha, rfl, rfl, rfl⟩
  simp [WetboekVanBurgerlijkeRechtsvordering.Appel.staatOpen, hv, hz]

/-- Art. 3:27 lid 2: vanaf welke dag loopt de termijn voor hoger beroep? Voor wie verscheen vanaf de uitspraak. Voor wie niet verscheen vanaf de betekening aan hem: bij name als hij was ingeschreven, anders bij openbaar exploot. -/
@[artikel "3:27" 2]
def Belanghebbende.beroepstermijnVanaf (b : Belanghebbende) (vonnis : Dag) (betekendBijName openbaarExploot : Option Dag) : Option Dag := match b with
  | .verschenen => some vonnis
  | .bijNameNietVerschenen => betekendBijName
  | .openbaarOpgeroepen => openbaarExploot

/-- Art. 3:27 lid 2 met art. 339 Rv: de laatste dag voor hoger beroep; `none`: de termijn loopt nog niet. -/
@[artikel "3:27" 2]
def Belanghebbende.beroepTot (b : Belanghebbende) (vonnis : Dag) (betekendBijName openbaarExploot : Option Dag) : Option Dag :=
  (b.beroepstermijnVanaf vonnis betekendBijName openbaarExploot).bind (AlgemeneTermijnenwet.einddag · (WetboekVanBurgerlijkeRechtsvordering.art339_termijn false))

/-- **Zolang de bank het vonnis niet thuis kreeg, loopt haar beroepstermijn niet**, ook niet door een bericht in de Staatscourant. Vonnis van 2 maart 2026: wie verscheen, heeft tot en met 2 juni; is de bank op 1 april bij name betekend, dan heeft zij tot en met 1 juli. -/
theorem art3_27_lid2_termijn (v : Dag) (e : Option Dag) : Belanghebbende.bijNameNietVerschenen.beroepTot v none e = none ∧ Belanghebbende.openbaarOpgeroepen.beroepTot v e none = none ∧
    Belanghebbende.verschenen.beroepTot (Datum.nr ⟨2026, 3, 2⟩) none none = some (Datum.nr ⟨2026, 6, 2⟩) ∧ Belanghebbende.bijNameNietVerschenen.beroepTot (Datum.nr ⟨2026, 3, 2⟩) (some (Datum.nr ⟨2026, 4, 1⟩)) none = some (Datum.nr ⟨2026, 7, 1⟩) := by
  refine ⟨rfl, rfl, by decide +kernel, by decide +kernel⟩

/-- Art. 3:27 lid 3: tegenbewijs staat alleen open voor wie niet bij name was gedagvaard en niet verscheen, en niet tegen een opvolger onder bijzondere titel die de onjuistheid niet kende. -/
@[artikel "3:27" 3]
def Belanghebbende.tegenbewijs (b : Belanghebbende) (tegenOnwetendeOpvolger : Bool) : Bool := b == .openbaarOpgeroepen && !tegenOnwetendeOpvolger

/-- **Wie bij name is gedagvaard en wegblijft, staat het slechtst**: geen cassatie en ook geen tegenbewijs. Wie alleen in de krant werd opgeroepen, mag later nog bewijzen dat het vonnis niet klopt, maar niet tegen een koper die van niets wist. -/
theorem art3_27_wegblijven (o : Bool) : [Belanghebbende.verschenen, .bijNameNietVerschenen, .openbaarOpgeroepen].map (·.cassatie) = [true, false, false] ∧ Belanghebbende.bijNameNietVerschenen.tegenbewijs o = false ∧ Belanghebbende.verschenen.tegenbewijs o = false ∧
    Belanghebbende.openbaarOpgeroepen.tegenbewijs o = !o := by cases o <;> decide

/-- Art. 3:27 lid 1, laatste zin, en 3:29 lid 4: het vonnis met de verklaring gaat het register pas in als het in kracht van gewijsde is. -/
@[artikel "3:27" 1, artikel "3:29" 4]
def art3_27_inschrijfbaar (toegewezen inKrachtVanGewijsde : Bool) : Bool := toegewezen && inKrachtVanGewijsde

/-- **Uitvoerbaar bij voorraad is hier niet genoeg**, anders dan bij een gewone uitspraak over een registergoed (art. 3:17 lid 1 onder e). -/
theorem art3_27_nietBijVoorraad (d : Dag) : (InschrijfbaarFeit.uitspraak { uitgesproken := d, uitvoerbaarBijVoorraad := true }).inschrijfbaar false = true ∧ art3_27_inschrijfbaar true false = false ∧ art3_27_inschrijfbaar true true = true := ⟨rfl, rfl, rfl⟩

/-- Art. 3:27 lid 2, 3:29 lid 3 en 3:301 lid 2: een rechtsmiddel moet binnen acht dagen in het rechtsmiddelenregister (art. 433 Rv) staan, op straffe van niet-ontvankelijkheid. -/
@[artikel "3:27" 2, artikel "3:29" 3, artikel "3:301" 2]
def rechtsmiddelIngeschrevenTot (ingesteld : Dag) : Option Dag := AlgemeneTermijnenwet.einddag ingesteld (.dagen 8)

vereist WetboekVanBurgerlijkeRechtsvordering art "433" voor rechtsmiddelIngeschrevenTot omdat "art. 3:27, 3:29 en 3:301: het register van rechtsmiddelen"
vereist WetboekVanBurgerlijkeRechtsvordering art "54" voor Openbaarmaking.oproepingVoldoet omdat "art. 3:27 lid 4: de openbare oproeping"

/-- Art. 3:301 lid 2 en, als hoofdregel, 3:29 lid 3: de laatste dag voor verzet na een betekening. "In afwijking van artikel 143" Rv begint de termijn ook als niet in persoon
is betekend. De duur blijft die van art. 143 Rv. -/
@[artikel "3:29" 3, artikel "3:301" 2]
def verzetNaBetekening (_inPersoon : Bool) (betekend : Dag) (alleenBuitenlandBekend : Bool := false) : Option Dag :=
  WetboekVanBurgerlijkeRechtsvordering.Verzetfeit.betekendInPersoon.uiterlijk betekend alleenBuitenlandBekend

/-- Nadere maatregelen van de rechter bij de betekening van het vonnis (art. 3:29 lid 3). -/
@[artikel "3:29" 3]
structure Betekeningsmaatregel where
  bevolen : Bool := false
  voldaan : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:29 lid 3, derde zin: de laatste dag voor verzet, ook voor rechtverkrijgenden zonder nieuwe inschrijving. De afwijking van art. 143 Rv geldt alleen bij betekening aan een verweerder die is `ingeschreven`; voor een ander blijft het gewone recht. Beval de rechter nadere maatregelen en is daaraan niet voldaan, dan geldt de afwijking niet. Leeskeuze: dan blijft art. 143 Rv over, zodat
alleen betekening in persoon de termijn laat lopen. Art. 3:301 lid 2 kent deze uitzondering niet. -/
@[artikel "3:29" 3]
def art3_29_lid3_verzetTot (m : Betekeningsmaatregel) (ingeschreven inPersoon : Bool) (betekend : Dag) (alleenBuitenlandBekend : Bool := false) : Option Dag :=
  if !ingeschreven || (m.bevolen && !m.voldaan) then (if inPersoon then WetboekVanBurgerlijkeRechtsvordering.Verzetfeit.betekendInPersoon else .betekendAnders).uiterlijk betekend alleenBuitenlandBekend
  else verzetNaBetekening inPersoon betekend alleenBuitenlandBekend

/-- **Bij een huis is een vonnis in de brievenbus wel genoeg.** Gewoon loopt de verzettermijn dan niet (art. 143 lid 2 Rv), hier wel: zo kan het register
snel worden bijgewerkt. -/
theorem art3_29_brievenbus (d : Dag) (b : Bool) : (verzetNaBetekening false d b).isSome = true ∧
    WetboekVanBurgerlijkeRechtsvordering.Verzetfeit.betekendAnders.uiterlijk d b = none := by
  constructor
  · cases b <;> simp [verzetNaBetekening, WetboekVanBurgerlijkeRechtsvordering.Verzetfeit.uiterlijk,
      WetboekVanBurgerlijkeRechtsvordering.Verzetfeit.begint, AlgemeneTermijnenwet.einddag, AlgemeneTermijnenwet.nominaleEinddag]
  · rfl

/-- **Is een bevel van de rechter over de betekening genegeerd, of staat de verweerder niet in het register, dan is de brievenbus toch niet genoeg.** Bij een vonnis in plaats van een leveringsakte (art. 3:301 lid 2) maakt dat niet uit. -/
theorem art3_29_lid3_maatregel (m : Betekeningsmaatregel) (p : Bool) (d : Dag) (b : Bool) : art3_29_lid3_verzetTot ⟨true, false⟩ true false d b = none ∧ (verzetNaBetekening false d b).isSome = true ∧ art3_29_lid3_verzetTot ⟨true, true⟩ true p d b = verzetNaBetekening p d b ∧
    art3_29_lid3_verzetTot ⟨false, false⟩ true p d b = verzetNaBetekening p d b ∧ art3_29_lid3_verzetTot ⟨true, false⟩ true true d b = verzetNaBetekening true d b ∧
    art3_29_lid3_verzetTot m false false d b = none ∧ art3_29_lid3_verzetTot m false true d b = verzetNaBetekening true d b := ⟨rfl, (art3_29_brievenbus d b).1, rfl, rfl, rfl, rfl, rfl⟩

/-- Een schriftelijke verklaring dat een inschrijving waardeloos is (art. 3:28 lid 1). -/
@[artikel "3:28" 1, artikel "3:28" 2]
structure Waardeloosheidsverklaring where
  schriftelijk : Bool := true
  /-- De verklaring vermeldt de feiten waarop de waardeloosheid berust. -/
  feitenVermeld : Bool := true
  ingeschreven : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:28 lid 1: voldoet de verklaring? Bij een hypotheek of beslag hoeven de feiten er niet in. Zij kan dan worden ingeschreven (lid 2). -/
@[artikel "3:28" 1, artikel "3:28" 2]
def Waardeloosheidsverklaring.voldoet (v : Waardeloosheidsverklaring) (hypotheekOfBeslag : Bool) : Bool := v.schriftelijk && (v.feitenVermeld || hypotheekOfBeslag)

/-- Art. 3:28 lid 1: moet hij de verklaring afgeven? Hij is iemand te wiens behoeve de inschrijving zou hebben gestrekt als zij niet waardeloos was, en de verzoeker heeft een onmiddellijk belang. -/
@[artikel "3:28" 1]
def art3_28_lid1_moetVerklaren (waardeloos strekteTeZijnenBehoeve verzocht onmiddellijkBelang : Bool) : Bool := waardeloos && strekteTeZijnenBehoeve && verzocht && onmiddellijkBelang

/-- Hebben allen verklaard? Per gerechtigde zijn verklaring, of `none`. -/
@[artikel "3:28" 2, artikel "3:29" 1]
def allenVerklaard (perGerechtigde : List (Option Waardeloosheidsverklaring)) (hypotheekOfBeslag : Bool) : Bool := !perGerechtigde.isEmpty && perGerechtigde.all (·.any (·.voldoet hypotheekOfBeslag))

/-- Art. 3:29 lid 1: verklaart de rechtbank de inschrijving waardeloos? Op vordering van de onmiddellijk belanghebbende, als de vereiste verklaringen niet zijn afgegeven. -/
@[artikel "3:29" 1]
def art3_29_lid1_verklaartWaardeloos (waardeloos gevorderdDoorOnmiddellijkBelanghebbende : Bool) (perGerechtigde : List (Option Waardeloosheidsverklaring)) (hypotheekOfBeslag : Bool) : Bool :=
  waardeloos && gevorderdDoorOnmiddellijkBelanghebbende && !allenVerklaard perGerechtigde hypotheekOfBeslag

/-- **Weigert één van de twee, dan is er de rechter.** Hebben allen verklaard, dan is die niet nodig. Een verklaring zonder feiten telt bij een hypotheek wel en bij een erfdienstbaarheid niet. Verklaren hoeft pas op verzoek van wie er een onmiddellijk belang bij heeft. -/
theorem art3_28_weigering : let kaal : Waardeloosheidsverklaring := { feitenVermeld := false }
    art3_29_lid1_verklaartWaardeloos true true [some {}, none] true = true ∧ art3_29_lid1_verklaartWaardeloos true true [some {}, some {}] true = false ∧ art3_29_lid1_verklaartWaardeloos true true [some kaal] true = false ∧
    art3_29_lid1_verklaartWaardeloos true true [some kaal] false = true ∧ art3_29_lid1_verklaartWaardeloos true false [none] true = false ∧
    art3_28_lid1_moetVerklaren true true true true = true ∧ art3_28_lid1_moetVerklaren true true false true = false ∧ art3_28_lid1_moetVerklaren true true true false = false ∧ art3_28_lid1_moetVerklaren false true true true = false := by decide

/-- Art. 3:29 lid 1, tweede zin: is deze rechtverkrijgende mee gedagvaard met de ingeschrevene van wie hij verkreeg? Als hij geen nieuwe inschrijving heeft genomen. -/
@[artikel "3:29" 1]
def art3_29_lid1_meeGedagvaard (ingeschreveneGedagvaard nieuweInschrijving : Bool) : Bool := ingeschreveneGedagvaard && !nieuweInschrijving

/-- Welk middel in eerste aanleg openstaat voor een ingeschreven verweerder, waar art. 3:29 lid 3, tweede zin, van uitgaat: verzet als niemand verscheen. Verscheen een medegedaagde, dan geldt het vonnis voor allen als op tegenspraak (art. 140 lid 3 Rv). Wie
zelf wegbleef, kan dan in hoger beroep als hij tegen zekerheid aan het vonnis voldoet (art. 335 lid 2 Rv). -/
@[artikel "3:29" 3]
def art3_29_lid3_middelVerweerder (verschenen medegedaagdeVerschenen : Bool) : Vonnismiddel := if verschenen || medegedaagdeVerschenen then .hogerBeroep else .verzet

/-- Art. 3:29 lid 3, tweede zin: welk middel heeft een rechtverkrijgende tegen het vonnis? Staat voor de ingeschreven `verweerder` geen verzet maar hoger beroep open, dan geldt dat ook voor hem, al verscheen hij zelf niet. Verscheen hij zelf, dan heeft hij nooit
verzet. `none`: hij is niet mee gedagvaard. -/
@[artikel "3:29" 3]
def art3_29_lid3_middelRechtverkrijgende (verweerder : Vonnismiddel) (zelfVerschenen nieuweInschrijving : Bool) : Option Vonnismiddel :=
  if !art3_29_lid1_meeGedagvaard true nieuweInschrijving then none else some (if verweerder == .verzet && !zelfVerschenen then .verzet else .hogerBeroep)

/-- **Wie een hypotheek overneemt en dat niet laat inschrijven, kan een proces missen dat hem wel bindt.** Verscheen de oude houder, dan heeft hij alleen hoger beroep, ook als hij zelf van niets wist. Met een eigen inschrijving moet hij apart worden gedagvaard. -/
theorem art3_29_lid1_opvolger (v : Vonnismiddel) (m z : Bool) : art3_29_lid1_meeGedagvaard true false = true ∧ art3_29_lid1_meeGedagvaard true true = false ∧ art3_29_lid1_meeGedagvaard false false = false ∧ art3_29_lid3_middelRechtverkrijgende (art3_29_lid3_middelVerweerder true m) z false = some .hogerBeroep ∧
    art3_29_lid3_middelRechtverkrijgende (art3_29_lid3_middelVerweerder false false) false false = some .verzet ∧ art3_29_lid3_middelRechtverkrijgende v true false = some .hogerBeroep ∧ art3_29_lid3_middelRechtverkrijgende v z true = none := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  cases v <;> rfl

/-- **Eén verschenen medegedaagde sluit het verzet voor iedereen**: bleven de ingeschreven verweerder en zijn rechtverkrijgende allebei weg, maar verscheen een ander, dan is er alleen hoger beroep. Voor wie wegbleef, staat dat volgens art. 335 lid 2 Rv open
als hij vooraf tegen zekerheid aan het vonnis voldoet. -/
theorem art3_29_lid3_medegedaagde (a : WetboekVanBurgerlijkeRechtsvordering.Appel) (h : { a with verstekGedaagde := false }.staatOpen = true) :
    art3_29_lid3_middelRechtverkrijgende (art3_29_lid3_middelVerweerder false true) false false = some .hogerBeroep ∧
    { a with verstekGedaagde := true, art140MetZekerheid := true }.staatOpen = true ∧ { a with verstekGedaagde := true, art140MetZekerheid := false }.staatOpen = false := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp_all [WetboekVanBurgerlijkeRechtsvordering.Appel.staatOpen]

/-- Een waardeloze inschrijving opruimen (art. 3:28 en 3:29). -/
@[artikel "3:28" 2, artikel "3:29" 4]
inductive Waardeloosheid where
  /-- Per vroegere gerechtigde zijn verklaring; `none`: hij gaf er geen. -/
  | verklaringen (perGerechtigde : List (Option Waardeloosheidsverklaring))
  /-- De rechtbank verklaarde de inschrijving waardeloos. -/
  | vonnis (inKrachtVanGewijsde ingeschreven : Bool)
  deriving DecidableEq, Repr

/-- Art. 3:28 lid 2 en 3:29 lid 4: is de bewaarder gemachtigd tot doorhaling? Alleen bij een hypotheek of beslag, en pas na inschrijving van de verklaringen van allen samen of van het vonnis. Bij iets anders blijft de oude inschrijving staan, met de
verklaring of het vonnis ernaast. -/
@[artikel "3:28" 2, artikel "3:29" 4]
def Waardeloosheid.doorhalen (w : Waardeloosheid) (hypotheekOfBeslag : Bool) : Bool := hypotheekOfBeslag && match w with
  | .verklaringen vs => allenVerklaard vs hypotheekOfBeslag && vs.all (·.any (·.ingeschreven))
  | .vonnis gewijsde ingeschreven => art3_27_inschrijfbaar true gewijsde && ingeschreven

/-- Een waardeloze erfdienstbaarheid wordt nooit doorgehaald. -/
theorem art3_28_erfdienstbaarheid (w : Waardeloosheid) : w.doorhalen false = false := rfl

/-- **Een verklaring in de la haalt niets door**: zij moeten er allemaal zijn en in het register staan. Ook een onherroepelijk vonnis werkt pas na inschrijving, en een vonnis waartegen nog beroep openstaat helemaal niet. -/
theorem art3_28_gezamenlijk (i : Bool) : let v : Waardeloosheidsverklaring := { ingeschreven := true }
    (Waardeloosheid.verklaringen [some v, some v]).doorhalen true = true ∧ (Waardeloosheid.verklaringen [some v, none]).doorhalen true = false ∧ (Waardeloosheid.verklaringen [some v, some {}]).doorhalen true = false ∧ (Waardeloosheid.verklaringen []).doorhalen true = false ∧
    (Waardeloosheid.vonnis true i).doorhalen true = i ∧ (Waardeloosheid.vonnis false i).doorhalen true = false := by cases i <;> decide

/-- Door welk artikel iemand zijn recht verliest. -/
@[artikel "3:30"]
inductive Verliesgrond where
  | art24 | art25 | art26 | art27
  deriving DecidableEq, Repr

/-- Art. 3:30: de Staat is aansprakelijk voor wie buiten eigen risico zijn recht verliest door art. 3:24, 3:25 of 3:27; daarnaast blijft de Dienst voor het kadaster aansprakelijk. -/
@[artikel "3:30"]
def Verliesgrond.staatAansprakelijk (g : Verliesgrond) (komtVoorEigenRekening : Bool) : Bool := g != .art26 && !komtVoorEigenRekening

vereist Kadasterwet art "117" lid 1 voor Verliesgrond.staatAansprakelijk omdat "art. 3:30: de aansprakelijkheid van de Dienst voor het kadaster"

/-- **Tegenover een authentiek vastgesteld feit verliest ook wie niets kon doen, en dan betaalt de Staat** (art. 3:25 en 3:30). Bij art. 3:26 verliest alleen wie het zelf kon voorkomen, en daar noemt art. 3:30 de Staat niet. -/
theorem art3_25_zonderVerwijt (b : Bool) : let koper : Registerverkrijger := ⟨true, true, false⟩
    (OnjuisteInschrijving.mk true false koper false).tegenwerpbaar = false ∧ Verliesgrond.art25.staatAansprakelijk false = true ∧
    (OnjuisteInschrijving.mk false false koper false).tegenwerpbaar = true ∧ (OnjuisteInschrijving.mk false true koper false).tegenwerpbaar = false ∧ Verliesgrond.art26.staatAansprakelijk b = false := by cases b <;> decide

/-- Art. 3:31: schrijft de wet voor een registergoed een notariële akte voor, dan moet de notaris een Nederlandse zijn. -/
@[artikel "3:31"]
def art3_31_akteVoldoet (g : Goed) (notarieel nederlandseNotaris : Bool) : Bool := notarieel && (!g.registergoed || nederlandseNotaris)

/-- **Een buitenlandse notaris is voor een huis niet genoeg**, voor een ander goed wel; een onderhandse akte voldoet nooit. -/
theorem art3_31_buitenlandseNotaris (g : Goed) (n : Bool) : art3_31_akteVoldoet voorbeeldGrond true false = false ∧ art3_31_akteVoldoet g true true = true ∧ art3_31_akteVoldoet voorbeeldFiets true false = true ∧
    art3_31_akteVoldoet g false n = false := ⟨by decide, by simp [art3_31_akteVoldoet], by decide, rfl⟩

end Wetgeving.BurgerlijkWetboek
