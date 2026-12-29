import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H04.Overleg
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H04a.Instemming

/-!
# Wet op de ondernemingsraden, hoofdstuk IVB (art. 31–31f): wat de raad moet weten

Bron: BWBR0002747, toestand van 18 februari 2023.
<https://wetten.overheid.nl/BWBR0002747/2023-02-18>
-/

namespace Wetgeving.WetOpDeOndernemingsraden

/-! ## Op verzoek en bij het begin (art. 31) -/

/-- Een vraag van de raad of een commissie om inlichtingen (art. 31 lid 1). -/
@[artikel "31" 1]
structure Informatieverzoek where
  /-- Redelijkerwijze nodig voor de taak (oordeel). -/
  nodig : Bool
  schriftelijkGevraagd : Bool
  deriving DecidableEq, Repr

/-- Het antwoord van de ondernemer. -/
@[artikel "31" 1]
structure Informatieantwoord where
  tijdig : Bool
  schriftelijk : Bool
  deriving DecidableEq, Repr

/-- Art. 31 lid 1: de ondernemer heeft voldaan: tijdig alles wat nodig is, en op papier als de raad dat vraagt. -/
@[artikel "31" 1]
def Informatieverzoek.voldaan (v : Informatieverzoek) (a : Option Informatieantwoord) : Bool :=
  !v.nodig || a.any fun a => a.tijdig && (!v.schriftelijkGevraagd || a.schriftelijk)

/-- **De raad kiest de vorm.** Een mondeling antwoord is niet genoeg als hij om stukken vroeg; zwijgen is het nooit. -/
theorem verzoek_vorm (t : Bool) : (Informatieverzoek.mk true true).voldaan (some ⟨t, false⟩) = false ∧ (Informatieverzoek.mk true false).voldaan none = false := by
  cases t <;> decide

/-- De ondernemer is een rechtspersoon. -/
@[artikel "31" 2]
def Rechtsvorm.rechtspersoon : Rechtsvorm → Bool
  | .natuurlijkePersoon | .personenvennootschap => false
  | _ => true

/-- De gegevens die de raad bij het begin van elke zittingsperiode schriftelijk krijgt (art. 31 lid 2). -/
@[artikel "31" 2]
inductive Begingegeven where
  /-- a -/
  | rechtsvorm
  /-- a, slot: de statuten. -/
  | statuten
  /-- b: naam en woonplaats van de persoon, de maten of de beherende vennoten. -/
  | eigenaren
  /-- c: naam en woonplaats van commissarissen of bestuursleden. -/
  | bestuurRechtspersoon
  /-- d: de groep, met wie daarin feitelijk zeggenschap heeft. -/
  | groep
  /-- e: wie op een andere manier duurzaam en wezenlijk invloed heeft. -/
  | duurzameBetrekkingen
  /-- f: organisatie, leidinggevenden en verdeling van bevoegdheden. -/
  | organisatie
  deriving DecidableEq, Repr

/-- Art. 31 lid 2 en 3: wat deze ondernemer moet geven. Een internationale groep of een buitenlandse relatie telt net zo goed (lid 3). -/
@[artikel "31" 2, artikel "31" 3]
def Begingegeven.verplicht (r : Rechtsvorm) (inGroep duurzameRelatie : Bool) : Begingegeven → Bool
  | .rechtsvorm | .organisatie => true
  | .statuten => r.rechtspersoon && r != .publiekrechtelijkeRechtspersoon
  | .eigenaren => !r.rechtspersoon
  | .bestuurRechtspersoon => r.rechtspersoon
  | .groep => inGroep
  | .duurzameBetrekkingen => duurzameRelatie

/-- **De raad weet altijd wie er achter het bedrijf zit**: ofwel de eigenaren, ofwel het bestuur van de rechtspersoon, en nooit allebei. -/
theorem begin_wieErachter (r : Rechtsvorm) (g d : Bool) :
    Begingegeven.eigenaren.verplicht r g d = !Begingegeven.bestuurRechtspersoon.verplicht r g d := by cases r <;> rfl

/-- Een gemeente hoeft geen statuten te geven, een stichting wel. -/
theorem begin_statuten (g d t : Bool) : Begingegeven.statuten.verplicht .publiekrechtelijkeRechtspersoon g d = false ∧
    Begingegeven.statuten.verplicht (.stichting t) g d = true := ⟨rfl, rfl⟩

/-- Art. 31 lid 2 en 4: de raad is op de hoogte: hij kreeg alles bij het begin, en wijzigingen daarna zo spoedig mogelijk. -/
@[artikel "31" 2, artikel "31" 4]
def art31_opDeHoogte (r : Rechtsvorm) (inGroep duurzameRelatie : Bool) (gekregen : List Begingegeven) (wijzigingenGemeld : Bool) : Bool :=
  wijzigingenGemeld && [Begingegeven.rechtsvorm, .statuten, .eigenaren, .bestuurRechtspersoon, .groep, .duurzameBetrekkingen, .organisatie].all fun b =>
    !b.verplicht r inGroep duurzameRelatie || gekregen.contains b

/-- Verzwijgt een ondernemer zijn moederbedrijf, dan voldoet hij niet, wat hij verder ook geeft. -/
theorem moeder_verzwegen (r : Rechtsvorm) (d w : Bool) (l : List Begingegeven) (h : l.contains .groep = false) : art31_opDeHoogte r true d l w = false := by
  simp only [art31_opDeHoogte, List.all_cons, h, Begingegeven.verplicht, Bool.not_true, Bool.or_false, Bool.false_and, Bool.and_false]

/-! ## Elk jaar (art. 31a lid 1 en 6, 31b, 31d) -/

/-- Wat de ondernemer uit zichzelf periodiek geeft (art. 31a, 31b en 31d). -/
@[artikel "31a" 1, artikel "31a" 6, artikel "31b" 1, artikel "31b" 2, artikel "31b" 3, artikel "31d" 1, artikel "31d" 2]
inductive Periodiek where
  /-- Art. 31a lid 1: werkzaamheden en resultaten in het verstreken tijdvak. -/
  | terugblik
  /-- Art. 31a lid 6: verwachtingen, ook over alle investeringen in binnen- en buitenland. -/
  | vooruitblik
  /-- Art. 31b lid 1: aantallen, groepen en het gevoerde sociale beleid. -/
  | socialeCijfers
  /-- Art. 31b lid 2: verwachte personeelsbezetting en sociaal beleid. -/
  | socialeVerwachting
  /-- Art. 31b lid 3: gegevens over uitzendkrachten. -/
  | uitzendkrachten
  /-- Art. 31d lid 1: beloningen per groep personeel. -/
  | beloningPersoneel
  /-- Art. 31d lid 2: beloningen van bestuur en toezichthouders. -/
  | beloningTop
  deriving DecidableEq, Repr

/-- Hoe vaak per jaar ten minste. -/
@[artikel "31a" 1, artikel "31a" 6, artikel "31b" 1, artikel "31b" 2, artikel "31b" 3, artikel "31d" 1, artikel "31d" 2]
def Periodiek.perJaar : Periodiek → Nat
  | .terugblik | .vooruitblik => 2
  | _ => 1

/-- Moet het schriftelijk? Verwachtingen mogen mondeling. -/
@[artikel "31a" 1, artikel "31a" 6, artikel "31b" 1, artikel "31b" 2, artikel "31b" 3, artikel "31d" 1, artikel "31d" 2]
def Periodiek.schriftelijk : Periodiek → Bool
  | .terugblik | .vooruitblik | .socialeVerwachting => false
  | _ => true

/-- Een onderneming voor zover art. 31d en 31e onderscheid maken. -/
@[artikel "31d" 6, artikel "31e"]
structure Beloningsplichtige where
  /-- In de regel werkzame personen. -/
  personen : Nat
  rechtsvorm : Rechtsvorm
  /-- Art. 31e onder a: een bestuurder of commissaris van een bv is een natuurlijk persoon met een aanmerkelijk belang (art. 4.6 Wet IB 2001). -/
  aanmerkelijkBelangBestuurder : Bool := false
  /-- Art. 31e onder b: klein of middelgroot volgens art. 2:396 of 2:397 BW. -/
  kleinOfMiddelgroot : Bool := false
  deriving DecidableEq, Repr

vereist WetInkomstenbelasting2001 art "4.6" voor Beloningsplichtige omdat "art. 31e onder a: het directe of indirecte belang"
vereist BurgerlijkWetboek art "2:396" voor Beloningsplichtige omdat "art. 31e onder b: wat een kleine rechtspersoon is"
vereist BurgerlijkWetboek art "2:397" voor Beloningsplichtige omdat "art. 31e onder b: wat een middelgrote rechtspersoon is"

/-- Art. 31e: vrijgesteld van art. 31d en van de jaarlijkse bespreking van art. 23 lid 2, tweede volzin. -/
@[artikel "31e"]
def Beloningsplichtige.vrijgesteld (b : Beloningsplichtige) : Bool :=
  (b.rechtsvorm == .beslotenVennootschap && b.aanmerkelijkBelangBestuurder) || (b.rechtsvorm.rechtspersoon && b.kleinOfMiddelgroot)

/-- Art. 31d lid 6 en 31e: de ondernemer moet over beloningen informeren, en art. 23 lid 2: er elk jaar over praten. -/
@[artikel "23" 2, artikel "31d" 6, artikel "31e"]
def Beloningsplichtige.plicht (b : Beloningsplichtige) : Bool := decide (grensBeloning ≤ b.personen) && !b.vrijgesteld

/-- **De directeur-grootaandeelhouder van een bv hoeft zijn salaris niet te laten zien; die van een nv wel.** -/
theorem dga_bvVrij (n : Nat) (h : 100 ≤ n) : (Beloningsplichtige.mk n .beslotenVennootschap true false).plicht = false ∧
    (Beloningsplichtige.mk n .naamlozeVennootschap true false).plicht = true := by
  simp [Beloningsplichtige.plicht, Beloningsplichtige.vrijgesteld, Rechtsvorm.rechtspersoon, grensBeloning, h]

/-- Onder de honderd personen zwijgt de wet over beloningen, bij elke rechtsvorm. -/
theorem beloning_grens (b : Beloningsplichtige) (h : b.personen < 100) : b.plicht = false := by
  simp [Beloningsplichtige.plicht, grensBeloning, Nat.not_le.2 h]

/-- Art. 23 lid 2, tweede volzin, en lid 7: over de beloningen is dit jaar gesproken, met erbij wie er volgens art. 24 lid 2 en 3 moet zijn. `besprekingen`: per overlegvergadering
over de beloningen wie er was. De rechtsvorm komt van `b`. -/
@[artikel "23" 2, artikel "23" 7]
def Beloningsplichtige.besproken (b : Beloningsplichtige) (o : Ondernemer) (raadZietAf : Bool) (besprekingen : List (List VerplichteAanwezige)) : Bool :=
  !b.plicht || besprekingen.any ({ o with rechtsvorm := b.rechtsvorm }.compleet raadZietAf)

/-- **Over de beloning van de top praat de raad met wie erover gaat.** Bij een nv met commissarissen telt een gesprek zonder hen niet, tenzij de raad daarvan afziet of het concern
vijf ondernemingsraden heeft. Eén gesprek per jaar is genoeg, geen gesprek niet. -/
theorem beloning_metCommissaris (z : Bool) (r : Nat) : let b : Beloningsplichtige := { personen := 100, rechtsvorm := .naamlozeVennootschap }
    let o : Ondernemer := { rechtsvorm := .naamlozeVennootschap, heeftCommissarissen := true, raden := r }
    b.besproken o z [[]] = (z || decide (5 ≤ r)) ∧ b.besproken o z [[.commissarissen]] = true ∧ b.besproken o z [] = false := by
  have hp : (Beloningsplichtige.mk 100 .naamlozeVennootschap false false).plicht = true := by decide
  by_cases h : 5 ≤ r <;> cases z <;> simp [Beloningsplichtige.besproken, Ondernemer.compleet, Ondernemer.aanwezig, hp, h]

/-- Art. 31a, 31b, 31d en 31e: welke periodieke gegevens deze ondernemer geeft. -/
@[artikel "31a" 1, artikel "31a" 6, artikel "31b" 1, artikel "31d" 6, artikel "31e"]
def Periodiek.verschuldigd (b : Beloningsplichtige) : Periodiek → Bool
  | .beloningPersoneel | .beloningTop => b.plicht
  | _ => true

/-- **De halfjaarcijfers passen bij de halfjaarlijkse bespreking.** Wat "ten behoeve van de bespreking van de algemene gang van zaken" tweemaal per jaar
komt, komt even vaak als die bespreking van art. 24. Alleen sociale cijfers en beloningen komen jaarlijks en grotendeels op papier. -/
theorem periodiek_ritme (p : Periodiek) : (p.perJaar = art24_lid1_perJaar ↔ p = .terugblik ∨ p = .vooruitblik) ∧
    (p.schriftelijk = true → p.perJaar = 1) := by cases p <;> decide

/-- Een kleinere onderneming geeft alleen de beloningen niet. -/
theorem periodiek_klein (p : Periodiek) (r : Rechtsvorm) (a k : Bool) :
    p.verschuldigd ⟨99, r, a, k⟩ = false ↔ p = .beloningPersoneel ∨ p = .beloningTop := by
  have h := beloning_grens ⟨99, r, a, k⟩ (by simp)
  cases p <;> simp [Periodiek.verschuldigd, h]

/-- Art. 31d lid 4: een groep van minder dan vijf mensen mag met andere functies worden samengevoegd, zodat er minstens vijf samen staan. -/
@[artikel "31d" 4]
def art31d_lid4_samenvoegen (groep : Nat) (samen : Nat) : Bool := decide (groep < 5) && decide (5 ≤ samen)

/-- **Privacy begint onder de vijf.** Een groep van vijf wordt apart getoond, en samenvoegen tot vier helpt niet. -/
theorem art31d_lid4_grens (g s : Nat) : art31d_lid4_samenvoegen g s = true ↔ g ≤ 4 ∧ 5 ≤ s := by
  simp [art31d_lid4_samenvoegen]; omega

/-- Art. 31d lid 3: de beloning als percentage van die van het vorige jaar, of van een andere groep, naar beneden afgerond op hele procenten. `none` als er
niets is om mee te vergelijken. -/
@[artikel "31d" 3]
def art31d_lid3_percentage (nu vergeleken : Nat) : Option Nat := if vergeleken = 0 then none else some (100 * nu / vergeleken)

/-- Gelijk gebleven is honderd procent. -/
theorem art31d_lid3_gelijk (b : Nat) (h : 0 < b) : art31d_lid3_percentage b b = some 100 := by
  simp [art31d_lid3_percentage, Nat.pos_iff_ne_zero.1 h, Nat.mul_div_cancel _ h]

/-! ## De jaarstukken (art. 31a lid 2–5, 7 en 8) -/

/-- Een financieel stuk voor de raad (art. 31a lid 2–5 en 7). -/
@[artikel "31a" 2, artikel "31a" 3, artikel "31a" 4, artikel "31a" 5, artikel "31a" 7]
inductive Jaarstuk where
  /-- Lid 2: jaarrekening, bestuursverslag en overige gegevens (art. 2:392 BW), in het Nederlands. -/
  | jaarrekening
  /-- Lid 3: de geconsolideerde jaarrekening van de groep. -/
  | geconsolideerd
  /-- Lid 3: zonder consolidatie: gegevens over het gezamenlijke resultaat. -/
  | groepsresultaat
  /-- Lid 4: wat deze onderneming aan het geheel bijdroeg. -/
  | bijdrageOnderneming
  /-- Lid 5: vervangende gegevens, aangewezen bij algemene maatregel van bestuur. -/
  | vervangend
  /-- Lid 7: meerjarenplan, raming of begroting, of een samenvatting. -/
  | begroting
  deriving DecidableEq, Repr

vereist BurgerlijkWetboek art "2:392" voor Jaarstuk omdat "art. 31a lid 2 en 3: de overige gegevens bij de jaarrekening"
vereist BurgerlijkWetboek art "2:405" voor Jaarstuk omdat "art. 31a lid 3: de geconsolideerde jaarrekening"
vereist BurgerlijkWetboek art "2:362" lid 6 voor Jaarstuk omdat "art. 31a lid 2, slot: de mededeling over een ernstig tekortschietende jaarrekening"

/-- De feiten over de jaarcijfers van de ondernemer. -/
@[artikel "31a" 2, artikel "31a" 3, artikel "31a" 4]
structure Jaarcijfers where
  rechtsvorm : Rechtsvorm
  /-- `some true`: in een groep met een geconsolideerde jaarrekening; `some false`: in een groep zonder. -/
  groep : Option Bool := none
  /-- De jaarrekening gaat over meer dan één onderneming. -/
  meerOndernemingen : Bool := false
  /-- Hij pleegt een plan, raming of begroting op te stellen. -/
  maaktBegroting : Bool := false
  deriving DecidableEq, Repr

/-- Art. 31a lid 2: de rechtsvormen met een jaarrekening volgens titel 9 van Boek 2 BW. -/
@[artikel "31a" 2]
def Rechtsvorm.metJaarrekening : Rechtsvorm → Bool
  | .naamlozeVennootschap | .beslotenVennootschap | .cooperatie | .onderlingeWaarborgmaatschappij => true
  | .vereniging t | .stichting t => t
  | _ => false

/-- Art. 31a lid 2–5 en 7: moet dit stuk naar de raad? -/
@[artikel "31a" 2, artikel "31a" 3, artikel "31a" 4, artikel "31a" 5, artikel "31a" 7]
def Jaarstuk.verschuldigd (j : Jaarcijfers) : Jaarstuk → Bool
  | .jaarrekening => j.rechtsvorm.metJaarrekening
  | .vervangend => !j.rechtsvorm.metJaarrekening
  | .geconsolideerd => j.groep == some true
  | .groepsresultaat => j.groep == some false
  | .bijdrageOnderneming => j.meerOndernemingen || j.groep == some true
  | .begroting => j.maaktBegroting

/-- **Geen enkele ondernemer kan de cijfers achterhouden vanwege zijn rechtsvorm**: wie geen jaarrekening maakt, geeft vervangende gegevens. -/
theorem jaarstukken_altijd (j : Jaarcijfers) : Jaarstuk.jaarrekening.verschuldigd j = !Jaarstuk.vervangend.verschuldigd j := by
  simp [Jaarstuk.verschuldigd]

/-- Wie alleen de cijfers van het hele concern geeft, moet erbij zeggen wat deze onderneming daaraan bijdroeg. -/
theorem concern_bijdrage (j : Jaarcijfers) (h : Jaarstuk.geconsolideerd.verschuldigd j = true) : Jaarstuk.bijdrageOnderneming.verschuldigd j = true := by
  simp only [Jaarstuk.verschuldigd] at h ⊢; simp [h]

/-- De vorm van de accountantsverklaring (art. 2:393 lid 6 BW), en of zij een onzekerheid over het voortbestaan meldt (art. 2:393 lid 5 onder h BW). -/
@[artikel "31a" 8]
structure Accountantsverklaring where
  afkeurend : Bool
  /-- Onder h: gerede twijfel of de rechtspersoon zijn werkzaamheden kan voortzetten. -/
  onzekerVoortbestaan : Bool
  deriving DecidableEq, Repr

vereist BurgerlijkWetboek art "2:393" lid 5 voor Accountantsverklaring omdat "art. 31a lid 8: de inhoud van de accountantsverklaring"

/-- Hoe "een negatieve verklaring … als bedoeld in artikel 393 lid 5, onderdeel h" wordt gelezen (art. 31a lid 8). -/
@[artikel "31a" 8]
inductive Lezing31a where
  /-- De verwijzing beslist: onderdeel h gaat over twijfel aan het voortbestaan. -/
  | verwijzing
  /-- Het woord beslist: negatief is afkeurend; dat staat in lid 6, niet in lid 5. -/
  | woord
  deriving DecidableEq, Repr

/-- Art. 31a lid 8: de accountant stuurt de verklaring zelf direct naar de raad. Leeskeuze: de verwijzing volgen. -/
@[artikel "31a" 8]
def art31a_lid8_naarRaad (v : Accountantsverklaring) (l : Lezing31a := .verwijzing) : Bool :=
  match l with | .verwijzing => v.onzekerVoortbestaan | .woord => v.afkeurend

/-- **De twee lezingen kunnen tegengesteld uitpakken.** Bij een goedgekeurde jaarrekening van een bedrijf dat dreigt om te vallen, waarschuwt de accountant
de raad alleen als de verwijzing telt; bij afgekeurde cijfers van een gezond bedrijf alleen als het woord telt. -/
@[verkeerdeVerwijzing in "31a" lid 8, staat BurgerlijkWetboek "2:393" lid 5 onder "h", bedoeld BurgerlijkWetboek "2:393" lid 6]
theorem art31a_lid8_lezingen (v : Accountantsverklaring) :
    art31a_lid8_naarRaad v .verwijzing ≠ art31a_lid8_naarRaad v .woord ↔ v.afkeurend ≠ v.onzekerVoortbestaan := by
  obtain ⟨a, o⟩ := v; cases a <;> cases o <;> decide

/-! ## Vooraf melden (art. 31c en 31f) -/

/-- Een voornemen dat de ondernemer zo spoedig mogelijk moet melden zonder dat de raad erover beslist. -/
@[artikel "31c", artikel "31f"]
inductive Meldplicht where
  /-- Art. 31c: een adviesopdracht aan een deskundige van buiten over een onderwerp van art. 27. -/
  | adviesopdracht (over : Instemmingsonderwerp)
  /-- Art. 31f: vaststellen, wijzigen of intrekken van een uitvoeringsovereenkomst of uitvoeringsreglement. -/
  | pensioenuitvoering (p : Pensioenuitvoering)
  deriving DecidableEq, Repr

vereist Pensioenwet art "1" voor Meldplicht omdat "art. 31f: uitvoeringsovereenkomst en uitvoeringsreglement"

/-- Art. 31f: de melding moet schriftelijk; bij art. 31c zegt de wet dat niet. -/
@[artikel "31c", artikel "31f"]
def Meldplicht.schriftelijk : Meldplicht → Bool
  | .adviesopdracht _ => false
  | .pensioenuitvoering _ => true

/-- Heeft de raad naast de melding ook instemmingsrecht over het voornemen zelf? -/
@[artikel "31c", artikel "31f"]
def Meldplicht.ookInstemming (fonds : Bool) : Meldplicht → Bool
  | .adviesopdracht _ => false
  | .pensioenuitvoering p => p.instemming fonds

/-- **Bij pensioen krijgt de raad altijd bericht, ook als hij niets te zeggen heeft.** Dat is de betekenis van art. 31f naast art. 27: zij is ruimer dan de
instemming bij een verplicht fonds en bij wijzigingen die de pensioenovereenkomst niet raken. -/
theorem pensioen_altijdMelden (p : Pensioenuitvoering) (f : Bool) : (Meldplicht.pensioenuitvoering p).schriftelijk = true ∧
    ((Meldplicht.pensioenuitvoering p).ookInstemming f = false ↔ f = true ∨ p = .overig false) := by
  refine ⟨rfl, ?_⟩
  cases p with
  | overig i => cases i <;> cases f <;> decide
  | _ => cases f <;> decide

/-- Een adviesopdracht over een instemmingsonderwerp hoeft alleen te worden gemeld; over een onderwerp van art. 25 is zij zelf adviesplichtig (onder n). -/
theorem adviesopdracht_alleenMelden (o : Instemmingsonderwerp) (f : Bool) : (Meldplicht.adviesopdracht o).ookInstemming f = false := rfl

/-! ## Elke eis telt

Laat één eis weg, en de uitkomst verandert. Zo valt het op als een voorwaarde bij het overnemen van de tekst is vergeten. -/

/-- Wie onder art. 31e valt: de bv met een bestuurder-aandeelhouder, en elke kleine of middelgrote rechtspersoon. Een grote bv zonder zo'n bestuurder niet, en een persoon nooit. -/
theorem vrijgesteld_wie (r : Rechtsvorm) (a k : Bool) (n : Nat) : (Beloningsplichtige.mk n r a k).vrijgesteld = true ↔ (r = .beslotenVennootschap ∧ a = true) ∨ (r.rechtspersoon = true ∧ k = true) := by
  cases a <;> cases k <;> simp [Beloningsplichtige.vrijgesteld]

/-- Een antwoord moet op tijd zijn en, als daarom is gevraagd, op papier; wat niet nodig is, hoeft niet. -/
theorem antwoord_elkeEis (g t s : Bool) : (Informatieverzoek.mk true g).voldaan (some ⟨t, s⟩) = (t && (!g || s)) ∧ (Informatieverzoek.mk false g).voldaan none = true := by
  cases g <;> cases t <;> cases s <;> decide

/-- Een stichting die alles gaf en wijzigingen meldt, voldoet; meldt zij die niet, dan niet. -/
theorem begin_wijzigingen (w : Bool) : art31_opDeHoogte (.stichting true) false false [.rechtsvorm, .statuten, .bestuurRechtspersoon, .organisatie] w = w ∧
    art31_opDeHoogte (.stichting true) false true [.rechtsvorm, .statuten, .bestuurRechtspersoon, .organisatie] w = false := by cases w <;> decide

/-- Welke rechtsvormen een jaarrekening geven. -/
theorem jaarrekening_wie (t : Bool) : [Rechtsvorm.naamlozeVennootschap, .beslotenVennootschap, .cooperatie, .onderlingeWaarborgmaatschappij, .stichting t, .vereniging t, .natuurlijkePersoon,
    .personenvennootschap, .publiekrechtelijkeRechtspersoon].map (·.metJaarrekening) = [true, true, true, true, t, t, false, false, false] := by cases t <;> decide

/-- Een groep zonder geconsolideerde cijfers geeft iets anders over het gezamenlijke resultaat, en wie begroot, laat dat zien. -/
theorem jaarstukken_groep (r : Rechtsvorm) (m b : Bool) : Jaarstuk.groepsresultaat.verschuldigd ⟨r, some false, m, b⟩ = true ∧ Jaarstuk.groepsresultaat.verschuldigd ⟨r, some true, m, b⟩ = false ∧
    Jaarstuk.geconsolideerd.verschuldigd ⟨r, none, m, b⟩ = false ∧ Jaarstuk.bijdrageOnderneming.verschuldigd ⟨r, none, m, b⟩ = m ∧ Jaarstuk.begroting.verschuldigd ⟨r, none, m, b⟩ = b := by
  cases m <;> cases b <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Alleen verwachtingen en de halfjaarcijfers mogen mondeling. -/
theorem mondeling_welke (p : Periodiek) : p.schriftelijk = false ↔ p = .terugblik ∨ p = .vooruitblik ∨ p = .socialeVerwachting := by cases p <;> decide

end Wetgeving.WetOpDeOndernemingsraden
