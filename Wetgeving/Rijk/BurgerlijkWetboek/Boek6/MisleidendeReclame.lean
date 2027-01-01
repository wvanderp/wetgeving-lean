import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.OneerlijkeHandelspraktijken
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.OnrechtmatigeDaadGevolgen

/-!
# Burgerlijk Wetboek Boek 6: misleidende en vergelijkende reclame tussen bedrijven (art. 6:194–6:196)

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>

Art. 6:194 beschermt ondernemers; consumenten hebben de afdeling over oneerlijke handelspraktijken. Vergelijkende reclame (art. 6:194a) kan door beide regelingen onrechtmatig zijn.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- In welke hoedanigheid de ander handelt (art. 6:194). -/
@[artikel "6:194" 1, artikel "6:194" 2, artikel "6:194" 3]
inductive Reclameontvanger where
  | bedrijf | beroep
  /-- Een organisatie zonder bedrijf, zoals een vereniging. -/
  | organisatie
  /-- Geen van deze, zoals een consument. -/
  | geen
  deriving DecidableEq, Repr

/-- De hoedanigheid van een partij. `Partij` houdt beroep en bedrijf niet uit elkaar, maar lid 1 noemt alleen het bedrijf. Daarom zegt `alleenBeroep` of iemand wel een beroep maar geen bedrijf uitoefent. -/
@[artikel "6:194" 1, artikel "6:194" 2]
def Partij.reclameontvanger (p : Partij) (alleenBeroep : Bool) : Reclameontvanger := if p.inBeroepOfBedrijf then (if alleenBeroep then .beroep else .bedrijf) else if p.natuurlijkPersoon then .geen else .organisatie

/-- Art. 6:194 lid 4: van de lijst bij een uitnodiging tot aankoop gelden alleen onder a tot en met d van art. 6:193e overeenkomstig. -/
@[artikel "6:194" 4]
def art6_194_lid4_overeenkomstig : Aankoopinformatie → Bool
  | .kenmerken | .identiteitEnAdres | .prijs | .afwijkendeUitvoering _ => true
  | .herroepingsrecht _ | .aanbiederIsHandelaar _ => false

/-- Informatie die in een mededeling aan een ondernemer ontbreekt of verborgen is (art. 6:194 lid 2–4). -/
@[artikel "6:194" 2, artikel "6:194" 3, artikel "6:194" 4]
inductive Reclameinformatie where
  /-- Informatie uit de lijst van art. 6:193e lid 1. -/
  | uitLijst (a : Aankoopinformatie) (uitnodigingTotAankoop blijktUitContext : Bool)
  /-- Lid 2: `nodig`: de ander heeft haar nodig om een geïnformeerd besluit te nemen (oordeel). -/
  | andere (nodig : Bool)
  deriving DecidableEq, Repr

/-- Art. 6:194 lid 2 en 4: is de informatie essentieel? Onder a tot en met d van art. 6:193e staat dat vast. Voor al het andere, ook een herroepingsrecht, is het een oordeel: `Reclameinformatie.andere`. -/
@[artikel "6:194" 2, artikel "6:194" 4]
def Reclameinformatie.essentieel : Reclameinformatie → Bool
  | .uitLijst a u c => art6_194_lid4_overeenkomstig a && a.essentieel u c
  | .andere n => n

/-- Een mededeling over goederen of diensten (art. 6:194). -/
@[artikel "6:194" 1, artikel "6:194" 2, artikel "6:194" 3]
structure Reclamemededeling where
  /-- De goederen of diensten worden in beroep of bedrijf aangeboden, door hem of door wie hem inhuurt. -/
  zakelijkAangeboden : Bool := true
  /-- Zij is openbaar gemaakt, of (bij een omissie) specifiek op een ander gericht. -/
  openbaar : Bool := true
  gericht : Bool := false
  /-- Lid 1: zij is in een of meer opzichten misleidend, zoals over aard, herkomst, voorraad, prijs, onderscheidingen, voorwaarden, garantie of identiteit. -/
  misleidend : Bool := false
  /-- Lid 2 en 3: wat er met essentiële informatie gebeurde. `none`: er is geen omissie aangevoerd. -/
  omissie : Option (Informatielot × Reclameinformatie) := none
  /-- Lid 2 en 3: de ander nam daardoor een besluit dat hij anders niet had genomen, of kon dat doen. -/
  anderBesluit : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:194 lid 2–4: een misleidende omissie, beoordeeld zoals bij consumenten (art. 6:193d lid 4). De ander handelt "in de uitoefening van een beroep, bedrijf of organisatie". -/
@[artikel "6:194" 2, artikel "6:194" 3, artikel "6:194" 4]
def Reclamemededeling.misleidendeOmissie (r : Reclamemededeling) (ander : Reclameontvanger) : Bool := ander != .geen && (r.openbaar || r.gericht) && r.omissie.any fun (l, i) => l.misleidendeOmissie i.essentieel r.anderBesluit

/-- Art. 6:194 lid 1 en 2: is de mededeling onrechtmatig jegens deze ander? Alleen jegens wie handelt "in de uitoefening van zijn bedrijf".
Leeskeuze: lid 2 en 3 zeggen alleen wanneer een mededeling misleidend is, ook voor een beroep of organisatie; onrechtmatig is zij alleen volgens lid 1, en dat noemt alleen het bedrijf. Andere lezing: lid 2 en 3 beschermen ook wie een beroep uitoefent en een
organisatie. Zonder art. 6:194 blijft art. 6:162 over. -/
@[artikel "6:194" 1, artikel "6:194" 2]
def Reclamemededeling.onrechtmatig (r : Reclamemededeling) (ander : Reclameontvanger) : Bool := r.zakelijkAangeboden && ander == .bedrijf && ((r.openbaar && r.misleidend) || r.misleidendeOmissie ander)

/-- **Een misleidende folder van een handelaar is jegens een ondernemer met een bedrijf onrechtmatig volgens art. 6:194 en jegens een consument volgens art. 6:193b.** Jegens een consument geldt art. 6:194 nooit. Wie alleen een beroep uitoefent, valt naar de letter buiten allebei. -/
theorem art6_194_naastConsument (p handelaar : Partij) (r : Reclamemededeling) (b : Bool) (h : p.consument = true) (hh : handelaar.inBeroepOfBedrijf = true) : r.onrechtmatig (p.reclameontvanger b) = false ∧
    ({ misleidend := true } : Reclamemededeling).onrechtmatig (handelaar.reclameontvanger false) = true ∧
    r.onrechtmatig (handelaar.reclameontvanger true) = false ∧ handelaar.consument = false ∧
    ({ van := handelaar, grond := .informatie { feitelijkOnjuist := false, misleidt := true, anderBesluit := true } } : Handelspraktijk).onrechtmatig = true := by
  simp only [Partij.consument, Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨by simp [Reclamemededeling.onrechtmatig, Partij.reclameontvanger, h.1, h.2], by simp [Reclamemededeling.onrechtmatig, Partij.reclameontvanger, hh],
    by simp [Reclamemededeling.onrechtmatig, Partij.reclameontvanger, hh], by simp [Partij.consument, hh], ?_⟩
  simp [Handelspraktijk.onrechtmatig, art6_193a_handelspraktijk, Partij.handelaar, hh, Oneerlijkheidsgrond.oneerlijk, Oneerlijkheidsgrond.misleidend, Verkoopinformatie.misleidend]

/-- **Laat een aanbieding aan een ondernemer de kenmerken, het adres, de prijs of een ongewone levering weg, dan staat vast dat iets essentieels ontbreekt; bij een herroepingsrecht niet** (lid 4). Jegens een consument is ook dat essentieel (art. 6:193e lid 1
onder e). Tussen bedrijven kan het dat alleen zijn als de ander het nodig had. -/
theorem art6_194_lid4_lijst : let zonder (i : Reclameinformatie) : Reclamemededeling := { omissie := some (.weggelaten, i), anderBesluit := true }
    [Aankoopinformatie.kenmerken, .identiteitEnAdres, .prijs, .afwijkendeUitvoering true, .afwijkendeUitvoering false, .herroepingsrecht true, .aanbiederIsHandelaar true].map (fun a => (zonder (.uitLijst a true false)).onrechtmatig .bedrijf) = [true, true, true, true, false, false, false] ∧
    (Aankoopinformatie.herroepingsrecht true).essentieel true false = true ∧ (zonder (.andere true)).onrechtmatig .bedrijf = true ∧ (zonder (.andere false)).onrechtmatig .bedrijf = false ∧ (zonder (.uitLijst .prijs true true)).onrechtmatig .bedrijf = false := by decide

/-- **Een vereniging zonder bedrijf die een spookfactuur krijgt, wordt volgens lid 2 misleid, maar jegens haar is dat volgens lid 1 niet onrechtmatig.** Hetzelfde geldt naar de letter voor wie een beroep uitoefent. -/
theorem art6_194_vereniging : let factuur : Reclamemededeling := { openbaar := false, gericht := true, omissie := some (.oogmerkVerzwegen, .andere false), anderBesluit := true }
    [Reclameontvanger.bedrijf, .beroep, .organisatie, .geen].map factuur.misleidendeOmissie = [true, true, true, false] ∧ [Reclameontvanger.bedrijf, .beroep, .organisatie, .geen].map factuur.onrechtmatig = [true, false, false, false] ∧
    (Partij.mk false false).reclameontvanger false = .organisatie := by decide

/-- **Gerichte misleiding, zoals een spookfactuur, valt alleen onder de regel als er iets essentieels ontbreekt of verborgen is**: lid 1 vraagt openbaarmaking. -/
theorem art6_194_spookfactuur : ({ openbaar := false, gericht := true, misleidend := true } : Reclamemededeling).onrechtmatig .bedrijf = false ∧
    ({ openbaar := false, gericht := true, omissie := some (.verborgen, .andere true), anderBesluit := true } : Reclamemededeling).onrechtmatig .bedrijf = true := by decide

/-- Vergelijkende reclame: een concurrent of zijn aanbod wordt genoemd, uitdrukkelijk of impliciet (art. 6:194a). -/
@[artikel "6:194a" 1, artikel "6:194a" 2, artikel "6:194a" 3]
structure VergelijkendeReclame where
  /-- Lid 1. -/
  noemtConcurrent : Bool := true
  /-- a: misleidend, zoals volgens art. 6:194. -/
  misleidend : Bool := false
  /-- a: wat er jegens consumenten oneerlijk aan is; een "misleidende handelspraktijk als bedoeld in de artikelen 193c tot en met 193g" is ook hier niet toegestaan. -/
  praktijk : Option Oneerlijkheidsgrond := none
  /-- b: vergelijkt wat in dezelfde behoefte voorziet of hetzelfde doel heeft. -/
  zelfdeBehoefte : Bool := true
  /-- c: objectief, over wezenlijke, relevante, controleerbare en representatieve kenmerken. -/
  objectief : Bool := true
  /-- d -/ schaptVerwarring : Bool := false
  /-- e: schaadt de goede naam of is kleinerend. -/
  kleinerend : Bool := false
  /-- f: bij een product met een benaming van oorsprong: vergeleken met een product met dezelfde benaming. `none`: niet van toepassing. -/
  zelfdeBenaming : Option Bool := none
  /-- g -/ oneerlijkVoordeel : Bool := false
  /-- h: stelt iets voor als imitatie of namaak van een beschermd merk. -/
  alsImitatie : Bool := false
  /-- Lid 3: verwijst naar een speciale aanbieding; en vermeldt duidelijk het einde (en zo nodig het begin), of "zolang de voorraad strekt". -/
  specialeAanbieding : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 6:194a lid 2 en 3: is de vergelijking geoorloofd? -/
@[artikel "6:194a" 1, artikel "6:194a" 2, artikel "6:194a" 3]
def VergelijkendeReclame.geoorloofd (v : VergelijkendeReclame) : Bool :=
  !v.noemtConcurrent || (!v.misleidend && !v.praktijk.any (·.misleidend) && v.zelfdeBehoefte && v.objectief && !v.schaptVerwarring && !v.kleinerend && v.zelfdeBenaming.getD true && !v.oneerlijkVoordeel && !v.alsImitatie && v.specialeAanbieding.getD true)

/-- **"Goedkoper dan supermarkt X" mag, als het klopt en controleerbaar is; "ruikt als merk Y" mag niet.** Champagne mag alleen met champagne worden vergeleken. -/
theorem art6_194a_voorbeelden : ({} : VergelijkendeReclame).geoorloofd = true ∧ ({ objectief := false } : VergelijkendeReclame).geoorloofd = false ∧ ({ alsImitatie := true } : VergelijkendeReclame).geoorloofd = false ∧
    ({ zelfdeBenaming := some false } : VergelijkendeReclame).geoorloofd = false ∧ ({ specialeAanbieding := some false } : VergelijkendeReclame).geoorloofd = false := by decide

/-- **Wat jegens een consument een misleidende praktijk is, is in vergelijkende reclame ook jegens de concurrent ongeoorloofd** (lid 2 onder a), zoals een claim van CO₂-compensatie. Onderdeel a noemt art. 6:193h en 6:193i niet: een praktijk die alleen agressief is, valt er niet onder. -/
theorem art6_194a_metConsument (g : Oneerlijkheidsgrond) (v : VergelijkendeReclame) (hn : v.noemtConcurrent = true) (h : g.misleidend = true) : ({ v with praktijk := some g } : VergelijkendeReclame).geoorloofd = false ∧
    ({ praktijk := some (.zwarteLijst (.ae_compensatie true)) } : VergelijkendeReclame).geoorloofd = false ∧ ({ praktijk := some (.agressieveLijst .g_medelijden) } : VergelijkendeReclame).geoorloofd = true := by
  refine ⟨by simp [VergelijkendeReclame.geoorloofd, hn, h], by decide, by decide⟩

/-! ## Bewijs, schade en verbod (art. 6:195 en 6:196) -/

/-- Degene die wordt aangesproken (art. 6:195). -/
@[artikel "6:195" 1, artikel "6:195" 2]
structure Adverteerder where
  /-- Hij heeft inhoud en inkleding geheel of ten dele zelf bepaald of laten bepalen. Een drukker of zender doet dat niet. -/
  bepaaldeInhoud : Bool
  bewijstGeenSchuld : Bool := false
  bewijstNietVoorRekening : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:195 lid 1: moet hij de juistheid en volledigheid van de feiten bewijzen? -/
@[artikel "6:195" 1]
def Adverteerder.bewijstFeiten (a : Adverteerder) : Bool := a.bepaaldeInhoud

/-- Art. 6:195 lid 1: heeft hij aan zijn bewijslast voldaan? Bij vergelijkende reclame moet hij de bewijzen ook "binnen korte termijn" aandragen; of de termijn kort genoeg was, is een oordeel. Op wie de inhoud niet bepaalde, rust deze last niet. -/
@[artikel "6:195" 1]
def Adverteerder.voldoetAanBewijslast (a : Adverteerder) (vergelijkend feitenBewezen binnenKorteTermijn : Bool) : Bool := !a.bewijstFeiten || (feitenBewezen && (!vergelijkend || binnenKorteTermijn))

/-- **Wie zich met een concurrent vergelijkt, moet zijn cijfers snel op tafel leggen; bij gewone reclame mag het bewijs later komen.** -/
theorem art6_195_korteTermijn (v k : Bool) : let a : Adverteerder := { bepaaldeInhoud := true }
    a.voldoetAanBewijslast true true k = k ∧ a.voldoetAanBewijslast false true k = true ∧ a.voldoetAanBewijslast v false k = false ∧ (Adverteerder.mk false false false).voldoetAanBewijslast v false k = true := by cases v <;> cases k <;> decide

/-- Art. 6:195 lid 2: is hij voor de schade aansprakelijk als onrechtmatig is gehandeld? Voor wie de inhoud niet bepaalde, geldt dit lid niet; dan blijft art. 6:162 met de gewone bewijslast. -/
@[artikel "6:195" 2]
def Adverteerder.aansprakelijk (a : Adverteerder) (onrechtmatig : Bool) : Bool := onrechtmatig && a.bepaaldeInhoud && !(a.bewijstGeenSchuld && a.bewijstNietVoorRekening)

/-- De schade van de ander door de mededeling, in centen (art. 6:195 lid 2 en 6:196 lid 1). -/
@[artikel "6:195" 2, artikel "6:196" 1]
structure Reclameschade where
  /-- De ontstane schade. -/
  geleden : Nat := 0
  /-- Schade die nog alleen dreigt. -/
  dreigend : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 6:195 lid 2: wat hij moet betalen: "de dientengevolge ontstane schade", dus niet wat nog alleen dreigt. -/
@[artikel "6:195" 2]
def Adverteerder.vergoeding (a : Adverteerder) (onrechtmatig : Bool) (s : Reclameschade) : Nat := if a.aansprakelijk onrechtmatig then s.geleden else 0

/-- Art. 6:196 lid 1: kan de rechter de mededeling verbieden en een rectificatie bevelen? Hij heeft "schade toegebracht of dreigt" dat te doen. -/
@[artikel "6:196" 1]
def art6_196_verbodEnRectificatie (onrechtmatig : Bool) (s : Reclameschade) (gevorderd : Bool) : Bool := onrechtmatig && (decide (0 < s.geleden) || decide (0 < s.dreigend)) && gevorderd

/-- Art. 6:196 lid 2: de mededeling, gezien als publicatie in het geval van art. 6:167 lid 2. Alleen als de vordering van lid 1 is toegewezen. `daad`: een eigen onrechtmatige daad waardoor hij volgens art. 6:162 voor dezelfde schade aansprakelijk kan zijn, ook als
hij de inhoud niet bepaalde. -/
@[artikel "6:196" 2]
def Adverteerder.alsPublicatie (a : Adverteerder) (onrechtmatig : Bool) (s : Reclameschade) (toegewezen : Bool) (daad : Option OnrechtmatigeDaad := none) : Publicatie :=
  let aansprakelijk := a.aansprakelijk onrechtmatig || daad.any (·.vergoedingsplicht)
  { feitelijk := true, onjuistOfMisleidend := art6_196_verbodEnRectificatie onrechtmatig s toegewezen, aansprakelijk := aansprakelijk, alleenOnbekendheid := !aansprakelijk }

/-- Art. 6:196 lid 2: wordt de vordering toegewezen tegen iemand die niet voor de schade aansprakelijk is, dan kan de rechter de kosten (deels) bij de eiser leggen, zoals in art. 6:167 lid 3. -/
@[artikel "6:196" 2]
def Adverteerder.kostenVoorEiser (a : Adverteerder) (onrechtmatig : Bool) (s : Reclameschade) (toegewezen : Bool) (kosten deel : Nat) (daad : Option OnrechtmatigeDaad := none) : Nat :=
  (a.alsPublicatie onrechtmatig s toegewezen daad).kostenVoorEiser kosten deel

/-- **De krant die de advertentie plaatste, moet haar niet meer plaatsen maar betaalt geen schade, en de kosten kunnen voor de eiser zijn.** De adverteerder zelf betaalt wel, en moet zijn cijfers bewijzen. -/
theorem art6_195_krant (k : Nat) : let krant : Adverteerder := { bepaaldeInhoud := false }
    let adverteerder : Adverteerder := { bepaaldeInhoud := true }
    let s : Reclameschade := { geleden := 100 }
    art6_196_verbodEnRectificatie true s true = true ∧ krant.vergoeding true s = 0 ∧ krant.kostenVoorEiser true s true k k = k ∧ krant.bewijstFeiten = false ∧ adverteerder.vergoeding true s = 100 ∧ adverteerder.kostenVoorEiser true s true k k = 0 ∧ adverteerder.bewijstFeiten = true := by
  simp [art6_196_verbodEnRectificatie, Adverteerder.vergoeding, Adverteerder.aansprakelijk, Adverteerder.kostenVoorEiser, Adverteerder.alsPublicatie, Publicatie.kostenVoorEiser, Publicatie.rectificatie, Adverteerder.bewijstFeiten]

/-- **Voor een verbod is een dreiging genoeg, voor vergoeding niet.** Dreigt er schade van `d`, dan kan de rechter verbieden, maar valt er niets te vergoeden. Zonder schade en zonder dreiging kan ook een verbod niet. -/
theorem art6_196_dreiging (a : Adverteerder) (g d : Nat) : art6_196_verbodEnRectificatie true { dreigend := d + 1 } true = true ∧ a.vergoeding true { dreigend := d } = 0 ∧
    art6_196_verbodEnRectificatie true { geleden := g + 1 } true = true ∧ (Adverteerder.mk true false false).vergoeding true { geleden := g, dreigend := d } = g ∧
    art6_196_verbodEnRectificatie true {} true = false ∧ art6_196_verbodEnRectificatie false { geleden := g } true = false ∧ art6_196_verbodEnRectificatie true { geleden := g } false = false := by
  simp [art6_196_verbodEnRectificatie, Adverteerder.vergoeding, Adverteerder.aansprakelijk]

/-- **De eiser draagt de kosten alleen als zijn vordering is toegewezen tegen iemand die niet voor de schade opdraait.** Wist de krant dat de advertentie vals was, dan is zij zelf volgens art. 6:162 aansprakelijk en blijven de kosten weg bij de eiser. -/
theorem art6_196_lid2_kosten (k : Nat) : let krant : Adverteerder := { bepaaldeInhoud := false }; let s : Reclameschade := { geleden := 100 }
    let daad (wist : Bool) : OnrechtmatigeDaad := { gedraging := { strijdMetOngeschrevenRecht := true }, dader := { geboren := ⟨1990, 1, 1⟩, schuld := wist }, op := ⟨2026, 3, 1⟩ }
    krant.kostenVoorEiser true s true k k (some (daad false)) = k ∧ krant.kostenVoorEiser true s true k k (some (daad true)) = 0 ∧ krant.kostenVoorEiser true s false k k = 0 ∧ krant.kostenVoorEiser true {} true k k = 0 := by
  have h0 : (OnrechtmatigeDaad.vergoedingsplicht { gedraging := { strijdMetOngeschrevenRecht := true }, dader := { geboren := ⟨1990, 1, 1⟩, schuld := false }, op := ⟨2026, 3, 1⟩ }) = false := by decide
  have h1 : (OnrechtmatigeDaad.vergoedingsplicht { gedraging := { strijdMetOngeschrevenRecht := true }, dader := { geboren := ⟨1990, 1, 1⟩, schuld := true }, op := ⟨2026, 3, 1⟩ }) = true := by decide
  simp [Adverteerder.kostenVoorEiser, Adverteerder.alsPublicatie, Adverteerder.aansprakelijk, art6_196_verbodEnRectificatie, Publicatie.kostenVoorEiser, Publicatie.rectificatie, h0, h1]

/-- **De adverteerder is pas vrij als hij twee dingen bewijst**: geen schuld, en ook geen andere grond waarop de reclame voor zijn rekening komt (art. 6:195 lid 2). -/
theorem art6_195_tweeBewijzen : (Adverteerder.mk true true false).aansprakelijk true = true ∧ (Adverteerder.mk true false true).aansprakelijk true = true ∧ (Adverteerder.mk true true true).aansprakelijk true = false := by decide

end Wetgeving.BurgerlijkWetboek
