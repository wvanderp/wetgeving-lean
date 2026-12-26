import Basis.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Verwantschap
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek1.Rechtsmiddelen

/-!
# Wetboek van Burgerlijke Rechtsvordering, art. 163–184: getuigen

Bron: BWBR0001827, toestand 2026-07-14.
<https://wetten.overheid.nl/BWBR0001827/2026-07-14>

Wie moet getuigen, wie mag zwijgen, en wat gebeurt er met wie niet komt of niets zegt? De bestuursrechter gebruikt een deel van deze regels
(art. 8:33, 8:46 en 8:63 Awb).
-/

namespace Wetgeving.WetboekVanBurgerlijkeRechtsvordering

open BurgerlijkWetboek (Verwantschap)

/-! ## De plicht en het verschoningsrecht (art. 165) -/

/-- De band van de getuige met een partij (art. 165 lid 2 onder a). -/
@[artikel "165" 2]
inductive Partijband where
  | geen
  /-- Echtgenoot, geregistreerd partner of levensgezel, ook een vroegere. -/
  | partner (vroeger : Bool)
  /-- Bloed- of aanverwant van de partij, of van haar echtgenoot, partner of levensgezel. -/
  | verwant (v : Verwantschap)
  deriving DecidableEq, Repr

/-- Iemand die als getuige wordt gehoord. -/
@[artikel "165" 1, artikel "165" 2]
structure Getuige where
  /-- Lid 1: "daartoe op wettige wijze opgeroepen". -/
  opgeroepen : Bool
  band : Partijband := .geen
  /-- Lid 2 onder a, slot: de partij treedt in hoedanigheid op, bijvoorbeeld als curator of burgemeester. -/
  partijInHoedanigheid : Bool := false
  /-- Lid 2 onder b: het gaat over wat hem als geheimhouder in ambt, beroep of betrekking is toevertrouwd. -/
  beroepsgeheim : Bool := false
  deriving DecidableEq, Repr

/-- Art. 165 lid 2 onder a: de familie van een partij, tot en met de tweede graad. -/
@[artikel "165" 2]
def Getuige.familierecht (g : Getuige) : Bool :=
  !g.partijInHoedanigheid && match g.band with
    | .geen => false
    | .partner _ => true
    | .verwant v => v.totEnMet 2

/-- Art. 165 lid 2: hij kan zich van het getuigen verschonen. -/
@[artikel "165" 2]
def Getuige.kanZichVerschonen (g : Getuige) : Bool := g.familierecht || g.beroepsgeheim

/-- Art. 165 lid 1 en 2: hij moet verklaren, als hij een beroep doet op elk recht dat hij heeft. -/
@[artikel "165" 1, artikel "165" 2]
def Getuige.moetVerklaren (g : Getuige) : Bool := g.opgeroepen && !g.kanZichVerschonen

/-- **De moeder van de burgemeester moet getuigen in een zaak van de gemeente.** Treedt een partij in hoedanigheid op, dan telt familie niet. -/
theorem art165_hoedanigheid (g : Getuige) (h : g.partijInHoedanigheid = true) (hb : g.beroepsgeheim = false) :
    g.moetVerklaren = g.opgeroepen := by simp [Getuige.moetVerklaren, Getuige.kanZichVerschonen, Getuige.familierecht, h, hb]

/-- **Een scheiding maakt niets uit**: ook de vroegere partner mag zwijgen. -/
theorem art165_vroegerePartner (g : Getuige) (w : Bool) (h : g.band = .partner w) (hh : g.partijInHoedanigheid = false) :
    g.moetVerklaren = false := by simp [Getuige.moetVerklaren, Getuige.kanZichVerschonen, Getuige.familierecht, h, hh]

/-- Wie door het antwoord op een vraag het gevaar loopt voor een misdrijf te worden veroordeeld (art. 165 lid 3). -/
@[artikel "165" 3]
inductive Strafgevaar where
  | niemand
  | getuigeZelf
  /-- Zijn echtgenoot, geregistreerd partner of levensgezel, ook een vroegere. -/
  | partner
  | verwant (v : Verwantschap)
  | ander
  deriving DecidableEq, Repr

/-- Art. 165 lid 3: hij hoeft deze vraag niet te beantwoorden. In de rechte lijn telt elke graad, in de zijlijn de tweede en derde. -/
@[artikel "165" 3]
def Strafgevaar.magVraagWeigeren : Strafgevaar → Bool
  | .getuigeZelf | .partner => true
  | .verwant v => v.rechteLijn || (v.zijlijn && v.totEnMet 3)
  | .niemand | .ander => false

/-- **Een oom moet getuigen in de zaak van zijn neef, maar hoeft hem niet aan een strafzaak te helpen.** Verwanten in de derde graad vallen
buiten lid 2 en binnen lid 3. -/
theorem art165_derdeGraad (g : Getuige) (v : Verwantschap) (hg : v.graad = 3) (h : g.band = .verwant v) (hb : g.beroepsgeheim = false) :
    g.moetVerklaren = g.opgeroepen ∧ (Strafgevaar.verwant v).magVraagWeigeren = true := by
  have hl := v.lijnen (by omega)
  constructor
  · simp [Getuige.moetVerklaren, Getuige.kanZichVerschonen, Getuige.familierecht, h, hb, Verwantschap.totEnMet, hg]
  · cases hz : v.zijlijn <;> simp [Strafgevaar.magVraagWeigeren, hl, hz, Verwantschap.totEnMet, hg]

/-- Een volle neef of nicht (vierde graad) heeft geen van beide rechten; een overgrootkind wel het tweede. -/
theorem art165_verder : (Strafgevaar.verwant ⟨2, 2⟩).magVraagWeigeren = false ∧ (Strafgevaar.verwant ⟨0, 4⟩).magVraagWeigeren = true := by decide

/-! ## Oproepen en niet komen (art. 164, 170–173 en 178) -/

/-- Hoe de getuige is opgeroepen (art. 170 lid 1). -/
@[artikel "170" 1]
inductive Oproepwijze where
  | exploot | aangetekendeBrief
  deriving DecidableEq, Repr

/-- Art. 170 lid 1: ten minste tien dagen voor het verhoor, waarbij de dag van de oproeping en die van het verhoor niet meetellen. Dezelfde
tien dagen gelden voor het opgeven van namen en woonplaatsen. -/
@[artikel "170" 1]
def art170_opTijd (opgeroepen verhoor : Dag) : Bool := decide (opgeroepen + 10 < verhoor)

/-- Precies tien dagen later is te vroeg: er moeten tien hele dagen tussen zitten. -/
theorem art170_tienVolleDagen (d : Dag) : art170_opTijd d (d + 10) = false ∧ art170_opTijd d (d + 11) = true := by
  simp [art170_opTijd]

/-- Wat een opgeroepen getuige doet, en wat nodig is om op te treden. -/
@[artikel "171", artikel "172", artikel "173" 1, artikel "173" 2, artikel "178"]
structure Getuigengedrag where
  wijze : Oproepwijze
  verschenen : Bool
  /-- Uitkomst van art. 165. -/
  moetVerklaren : Bool
  /-- Hij weigert de eed of zijn verklaring. -/
  weigert : Bool := false
  /-- Hij is zelf partij (art. 164). -/
  isPartij : Bool := false
  /-- Art. 173 lid 1: de belanghebbende partij vraagt om gijzeling. -/
  gijzelingVerzocht : Bool := false
  /-- Art. 173 lid 2: het belang van de waarheidsvinding rechtvaardigt gijzeling (oordeel). -/
  belangRechtvaardigt : Bool := false
  deriving DecidableEq, Repr

/-- Art. 171: na een aangetekende brief volgt op verzoek eerst een oproeping bij exploot. -/
@[artikel "171"]
def Getuigengedrag.opnieuwBijExploot (g : Getuigengedrag) : Bool := !g.verschenen && g.wijze == .aangetekendeBrief

/-- Art. 172: de rechter kan hem door de openbare macht laten halen, maar alleen als hij bij exploot was opgeroepen. -/
@[artikel "172"]
def Getuigengedrag.openbareMacht (g : Getuigengedrag) : Bool := !g.verschenen && g.wijze == .exploot

/-- **De politie haalt niemand op die alleen een brief kreeg.** Voor wie niet komt, staat altijd precies één van de twee wegen open. -/
theorem art171_172 (g : Getuigengedrag) (h : g.verschenen = false) : g.openbareMacht = !g.opnieuwBijExploot := by
  obtain ⟨w, _, _, _, _, _, _⟩ := g
  subst h; cases w <;> rfl

/-- Art. 173 lid 1 en 2: gijzelen kan als hij weigert te verklaren terwijl hij dat moet, op verzoek, en nooit bij een partij. -/
@[artikel "173" 1, artikel "173" 2]
def Getuigengedrag.gijzeling (g : Getuigengedrag) : Bool :=
  g.weigert && g.moetVerklaren && g.gijzelingVerzocht && !g.isPartij && g.belangRechtvaardigt

/-- Art. 173 lid 1 en 3: de laatste dag van de gijzeling. Zij duurt ten hoogste een jaar, en stopt eerder als hij verklaart of als het belang
haar niet meer rechtvaardigt. -/
@[artikel "173" 1, artikel "173" 3]
def art173_uiterlijk (begin_ : Dag) (verklaard nietMeerGerechtvaardigd : Option Dag) : Dag :=
  min (Kalender.jarenLater begin_ 1) (min (verklaard.getD (Kalender.jarenLater begin_ 1)) (nietMeerGerechtvaardigd.getD (Kalender.jarenLater begin_ 1)))

/-- **Wie blijft zwijgen, komt na een jaar vrij.** -/
theorem art173_eenJaar (b : Dag) (v n : Option Dag) : art173_uiterlijk b v n ≤ Kalender.jarenLater b 1 := Nat.min_le_left _ _

/-- Art. 178: hij kan de vergeefse kosten moeten betalen. -/
@[artikel "178"]
def Getuigengedrag.kosten (g : Getuigengedrag) : Bool := !g.verschenen || (g.weigert && g.moetVerklaren)

/-- Art. 164 lid 2: de rechter mag conclusies verbinden aan het zwijgen of wegblijven van een partij. -/
@[artikel "164" 2]
def Getuigengedrag.gevolgtrekking (g : Getuigengedrag) : Bool := g.isPartij && g.moetVerklaren && (!g.verschenen || g.weigert)

/-- **Een partij die zwijgt, gaat niet in gijzeling maar kan wel de zaak verliezen.** -/
theorem art164_partijZwijgt (g : Getuigengedrag) (hp : g.isPartij = true) (hm : g.moetVerklaren = true) (hw : g.weigert = true) :
    g.gijzeling = false ∧ g.gevolgtrekking = true := by simp [Getuigengedrag.gijzeling, Getuigengedrag.gevolgtrekking, hp, hm, hw]

/-- **Wie mag zwijgen, kan daarvoor niet worden gegijzeld of op kosten gejaagd.** Hij moet wel komen. -/
theorem art165_gevolgen (g : Getuige) (d : Getuigengedrag) (hd : d.moetVerklaren = g.moetVerklaren) (h : g.kanZichVerschonen = true) :
    d.gijzeling = false ∧ d.kosten = !d.verschenen := by
  have : d.moetVerklaren = false := by simp [hd, Getuige.moetVerklaren, h]
  simp [Getuigengedrag.gijzeling, Getuigengedrag.kosten, this]

/-! ## Waar het verhoor is (art. 174–176) -/

/-- Waarom de getuige niet gewoon naar het gerechtsgebouw komt. -/
@[artikel "174" 1, artikel "174" 2, artikel "175", artikel "176" 1]
structure Verhoorbeletsel where
  /-- Art. 174: hij woont te ver weg. -/
  teVer : Bool := false
  /-- Art. 175: hij is ziek of anders verhinderd. -/
  verhinderd : Bool := false
  /-- Art. 176: hij woont in het buitenland, en geen verdrag of verordening bepaalt iets anders. -/
  buitenland : Bool := false
  isPartij : Bool := false
  deriving DecidableEq, Repr

/-- Wie hem hoort. -/
@[artikel "174" 1, artikel "175", artikel "176" 1]
inductive Verhoorder where
  | zaakrechter
  /-- De rechter van gelijke rang van zijn woonplaats. -/
  | rechterWoonplaats
  /-- De rechter gaat naar hem toe. -/
  | rechterAanHuis
  | buitenlandseAutoriteit
  | consulaireAmbtenaar
  deriving DecidableEq, Repr

/-- Art. 174–176: kan deze hem horen? Een partij die te ver weg woont, moet zelf komen. -/
@[artikel "174" 1, artikel "174" 2, artikel "175", artikel "176" 1]
def Verhoorbeletsel.kanHoren (b : Verhoorbeletsel) : Verhoorder → Bool
  | .zaakrechter => true
  | .rechterWoonplaats => (b.teVer && !b.isPartij) || b.verhinderd
  | .rechterAanHuis => b.verhinderd
  | .buitenlandseAutoriteit | .consulaireAmbtenaar => b.buitenland

/-- **Voor een zieke partij kan de rechter in haar woonplaats wel, voor een verre partij niet.** -/
theorem art174_partij : Verhoorbeletsel.kanHoren { teVer := true, isPartij := true } .rechterWoonplaats = false ∧
    Verhoorbeletsel.kanHoren { teVer := true } .rechterWoonplaats = true ∧
    Verhoorbeletsel.kanHoren { verhinderd := true, isPartij := true } .rechterWoonplaats = true := by decide

/-! ## Eed en waarde van de verklaring (art. 163 en 177) -/

/-- Een afgelegde getuigenverklaring. -/
@[artikel "163", artikel "177" 2, artikel "177" 3, artikel "177" 4]
structure Getuigenverklaring where
  /-- Art. 163: over feiten die hij zelf waarnam. -/
  eigenWaarneming : Bool
  leeftijd : Nat
  beseftEed : Bool := true
  beedigd : Bool
  /-- Lid 3: het vonnis geeft reden waarom het deze verklaring mede gebruikt. -/
  redenInVonnis : Bool := false
  /-- Lid 4: het vonnis vermeldt dat de eed ten onrechte niet is afgenomen en dat opnieuw horen niet kan. -/
  gemisVermeld : Bool := false
  deriving DecidableEq, Repr

/-- Art. 177 lid 2 en 3: onder ede, behalve wie nog geen zestien is of de eed niet voldoende begrijpt; die wordt aangemaand. -/
@[artikel "177" 2, artikel "177" 3]
def art177_beedigen (leeftijd : Nat) (beseftEed : Bool) : Bool := decide (16 ≤ leeftijd) && beseftEed

/-- Art. 163 en 177: mag de rechter deze verklaring als bewijs gebruiken? -/
@[artikel "163", artikel "177" 2, artikel "177" 3, artikel "177" 4]
def Getuigenverklaring.bruikbaar (v : Getuigenverklaring) : Bool :=
  v.eigenWaarneming && if art177_beedigen v.leeftijd v.beseftEed then v.beedigd || v.gemisVermeld else v.redenInVonnis

/-- **De verklaring van een kind telt mee, als de rechter uitlegt waarom.** -/
theorem art177_kind (v : Getuigenverklaring) (h : v.leeftijd < 16) (he : v.eigenWaarneming = true) : v.bruikbaar = v.redenInVonnis := by
  have : ¬ 16 ≤ v.leeftijd := by omega
  simp [Getuigenverklaring.bruikbaar, art177_beedigen, he, this]

/-- **Van horen zeggen is geen getuigenbewijs**, ook niet onder ede. -/
theorem art163_horenZeggen (v : Getuigenverklaring) (h : v.eigenWaarneming = false) : v.bruikbaar = false := by
  simp [Getuigenverklaring.bruikbaar, h]

/-! ## Het verhoor en het verslag (art. 179–181 en 184) -/

/-- Een andere getuige die ook op de zitting is (art. 179 lid 1). -/
@[artikel "179" 1]
structure Medegetuige where
  gehoord : Bool
  isPartij : Bool := false
  deriving DecidableEq, Repr

/-- Art. 179 lid 1: hij mag bij het verhoor van een ander zijn. Wie nog moet worden gehoord wacht buiten, behalve een partij. -/
@[artikel "179" 1]
def Medegetuige.magErbijZijn (m : Medegetuige) : Bool := m.gehoord || m.isPartij

/-- Een partij kan haar eigen verklaring dus afstemmen op wat zij eerst hoort. -/
theorem art179_alleenPartijHoortVooraf (m : Medegetuige) (h : m.gehoord = false) : m.magErbijZijn = true ↔ m.isPartij = true := by
  simp [Medegetuige.magErbijZijn, h]

/-- Het proces-verbaal van een getuigenverhoor (art. 180 lid 1–3 en 5). -/
@[artikel "180" 1, artikel "180" 2, artikel "180" 3, artikel "180" 5]
structure Verhoorverslag where
  /-- Lid 1: de in acht genomen vormen en wat er voorviel. -/
  verloopVermeld : Bool
  /-- Lid 2: voorgelezen aan de getuige, die mocht veranderen en aanvullen. -/
  voorgelezen : Bool
  getuigeOndertekende : Bool
  /-- Lid 3: de weigering of verhindering om te ondertekenen is vermeld. -/
  nietOndertekendVermeld : Bool := false
  rechterOndertekende : Bool
  deriving DecidableEq, Repr

/-- Art. 180 lid 1–3 en 5: het proces-verbaal voldoet. -/
@[artikel "180" 1, artikel "180" 2, artikel "180" 3, artikel "180" 5]
def Verhoorverslag.inOrde (p : Verhoorverslag) : Bool :=
  p.verloopVermeld && p.voorgelezen && (p.getuigeOndertekende || p.nietOndertekendVermeld) && p.rechterOndertekende

/-- **Een getuige kan het verslag niet tegenhouden door niet te tekenen; de rechter wel.** -/
theorem art180_handtekening (g : Bool) :
    Verhoorverslag.inOrde ⟨true, true, g, true, true⟩ = true ∧ Verhoorverslag.inOrde ⟨true, true, g, true, false⟩ = false := by
  cases g <;> decide

/-- Art. 180 lid 1 en 181: moet er een proces-verbaal komen? Alleen van een afzonderlijke zitting, en niet in een zaak zonder hoger beroep,
tenzij het hof haar in eerste aanleg behandelt. -/
@[artikel "180" 1, artikel "181" 1, artikel "181" 2]
def art181_verslagNodig (afzonderlijkeZitting hofInEersteAanleg : Bool) (b : Beloop) : Bool :=
  afzonderlijkeZitting && (hofInEersteAanleg || art332_lid1_appellabel b)

/-- **Bij een vordering tot en met € 1750 staat de verklaring alleen kort in het vonnis**, want geen hogere rechter hoeft haar te lezen. -/
theorem art181_kleineZaak (z : Bool) (c : Nat) (h : c ≤ 175000) : art181_verslagNodig z false (.bepaald c) = false := by
  have : ¬ 175000 < c := by omega
  simp [art181_verslagNodig, art332_lid1_appellabel, this]

/-- Art. 184: een vormfout maakt het verhoor alleen nietig als een partij erdoor is benadeeld en herstel niet kan. Voor de eed geldt art. 177
lid 4. -/
@[artikel "184"]
def art184_nietig (overDeEed benadeeld herstelbaar : Bool) : Bool := !overDeEed && benadeeld && !herstelbaar

/-- **Een vergeten eed maakt het verhoor niet nietig, maar de verklaring wel onbruikbaar** zolang het vonnis het gemis niet verantwoordt. -/
theorem art184_eed (v : Getuigenverklaring) (hl : art177_beedigen v.leeftijd v.beseftEed = true) (hb : v.beedigd = false)
    (hg : v.gemisVermeld = false) (b h : Bool) : art184_nietig true b h = false ∧ v.bruikbaar = false := by
  simp [art184_nietig, Getuigenverklaring.bruikbaar, hl, hb, hg]

end Wetgeving.WetboekVanBurgerlijkeRechtsvordering
