import Wetgeving.Rijk.BurgerlijkWetboek.Boek5.BouwenEnToegang

/-!
# Burgerlijk Wetboek Boek 5, titel 5: mandeligheid (art. 5:60–5:69)

Bron: BWBR0005288, toestand 1 januari 2024. <https://wetten.overheid.nl/BWBR0005288/2024-01-01>

Een mandelige zaak is een gemeenschap van Boek 3 (`Deelgenootschap`) die aan de erven vastzit. Dikte en diepte in millimeters.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Ontstaan en einde (art. 5:60–5:62) -/

/-- Hoe een zaak mandelig wordt (art. 5:60 en 5:62). -/
@[artikel "5:60", artikel "5:62" 1, artikel "5:62" 2]
inductive OntstaanMandeligheid where
  /-- Art. 5:60: een zaak van de eigenaars van twee of meer erven, bij akte bestemd tot gemeenschappelijk nut van die erven. -/
  | bestemming (zaak : Object) (eigenaars : Deelgenootschap) (totNutVanDeErven notarieleAkte ingeschreven : Bool)
  /-- Art. 5:62 lid 1: een vrijstaande scheidsmuur, hek of heg waar de grens in de lengte onderdoor loopt. -/
  | vrijstaandeAfscheiding (a : Afscheiding) (grensEronderdoor verschillendeEigenaars : Bool)
  /-- Art. 5:62 lid 2: de scheidsmuur die twee gebouwen of werken gemeen hebben. -/
  | gemeneMuur (verschillendeEigenaars : Bool)
  deriving DecidableEq, Repr

/-- Is de zaak mandelig? Een muur die maar aan één kant iets steunt staat niet vrij. -/
@[artikel "5:60", artikel "5:62" 1, artikel "5:62" 2]
def OntstaanMandeligheid.mandelig : OntstaanMandeligheid → Bool
  | .bestemming zaak eigenaars nut akte ingeschreven => art3_3_onroerend zaak && eigenaars.isGemeenschap && nut && akte && ingeschreven
  | .vrijstaandeAfscheiding a grens verschillend => grens && verschillend && match a with
    | .muur steunt => !steunt
    | .hek | .heg => true
    | .greppel | .watergang _ => false
  | .gemeneMuur verschillend => verschillend

/-- **De schutting op de grens is van allebei, zonder dat iemand iets hoeft te regelen; het gezamenlijke pad pas na notaris en register.** Een sloot op de grens wordt nooit mandelig; daar geldt art. 5:59. -/
theorem art5_62_schutting (z : Object) (g : Deelgenootschap) (n : Bool) : (OntstaanMandeligheid.vrijstaandeAfscheiding .hek true true).mandelig = true ∧ (OntstaanMandeligheid.bestemming z g n true false).mandelig = false ∧
    (OntstaanMandeligheid.bestemming voorbeeldPerceel voorbeeldBoedel true true true).mandelig = true ∧
    (OntstaanMandeligheid.vrijstaandeAfscheiding (.watergang false) true true).mandelig = false ∧ Grenssloot.gemeenschappelijkGebruik {} = true := by
  refine ⟨rfl, by simp [OntstaanMandeligheid.mandelig], by decide, rfl, rfl⟩

/-- **Staat een muur, hek of heg vermoedelijk op de grens (art. 5:36), dan is hij vermoedelijk ook mandelig.** De uitzondering is dezelfde: een muur die maar aan één kant een gebouw steunt. -/
theorem art5_36_en_62 (a : Afscheiding) (hg : a ≠ .greppel) (hw : ∀ b, a ≠ .watergang b) : (OntstaanMandeligheid.vrijstaandeAfscheiding a a.middenIsGrens true).mandelig = a.middenIsGrens := by
  cases a <;> simp_all [OntstaanMandeligheid.mandelig, Afscheiding.middenIsGrens]

/-- Waardoor mandeligheid uit art. 5:60 eindigt (art. 5:61 lid 1). -/
@[artikel "5:61" 1]
inductive EindeMandeligheid where
  /-- a -/
  | gemeenschapEindigt
  /-- b: opheffing van de bestemming door de mede-eigenaars. -/
  | bestemmingOpgeheven (notarieleAkte ingeschreven : Bool)
  /-- c: het nut is geëindigd; `voorElkErf`: voor elk van de erven. -/
  | nutGeeindigd (voorElkErf : Bool)
  deriving DecidableEq, Repr

@[artikel "5:61" 1]
def EindeMandeligheid.eindigt : EindeMandeligheid → Bool
  | .gemeenschapEindigt => true
  | .bestemmingOpgeheven akte ingeschreven => akte && ingeschreven
  | .nutGeeindigd elk => elk

/-- Art. 5:61 lid 2: het einde van het nut kan worden ingeschreven, maar hoeft niet voor het einde zelf. Is het niet ingeschreven, dan beschermt art. 3:24 een koper die er niets van wist en zijn eigen koop wel liet inschrijven. -/
@[artikel "5:61" 2]
def art5_61_tegenKoper (e : EindeMandeligheid) (ingeschreven : Bool) (koper : Registerverkrijger) : Bool := e.eindigt && (ingeschreven || art3_24_tegenwerpbaar .anderInschrijfbaar koper)

/-- **Een gezamenlijke waterput die niemand meer nodig heeft, houdt vanzelf op mandelig te zijn, maar een onwetende koper merkt daar niets van.** Heeft één erf er nog nut van, dan blijft alles zoals het was. -/
theorem art5_61_put : art5_61_tegenKoper (.nutGeeindigd true) false ⟨true, true, false⟩ = false ∧ art5_61_tegenKoper (.nutGeeindigd true) true ⟨true, true, false⟩ = true ∧ art5_61_tegenKoper (.nutGeeindigd true) false ⟨true, true, true⟩ = true ∧
    art5_61_tegenKoper (.nutGeeindigd true) false ⟨true, false, false⟩ = true ∧
    (EindeMandeligheid.nutGeeindigd false).eindigt = false ∧ (EindeMandeligheid.bestemmingOpgeheven true false).eindigt = false := by decide

/-! ## Vast aan het erf (art. 5:63 en 5:66) -/

/-- Art. 5:63 lid 2: een vordering tot verdeling van een mandelige zaak is uitgesloten; de aard verzet zich (art. 3:178 lid 1). -/
@[artikel "5:63" 2]
def art5_63_kanVerdelingVorderen (m : OntstaanMandeligheid) (e : Verdelingseiser) (uitsluitingen : List Verdelingsuitsluiting) (op : Dag) : Bool := e.kanVorderen m.mandelig uitsluitingen op

/-- **Van een gewone gemeenschap kan niemand worden vastgehouden, van een gezamenlijke muur komt niemand af**, ook een schuldeiser niet. -/
theorem art5_63_muur (e : Verdelingseiser) (u : List Verdelingsuitsluiting) (op : Dag) : art5_63_kanVerdelingVorderen (.gemeneMuur true) e u op = false ∧
    art5_63_kanVerdelingVorderen (.gemeneMuur false) (.deelgenoot "A") [] op = true := by
  refine ⟨by cases e <;> simp [art5_63_kanVerdelingVorderen, OntstaanMandeligheid.mandelig, Verdelingseiser.kanVorderen], rfl⟩

/-- Aan wie een mede-eigenaar zijn aandeel in de mandelige zaak wil overdragen (art. 5:63 lid 1 en 5:66 lid 1). -/
@[artikel "5:63" 1, artikel "5:66" 1]
inductive Aandeeloverdracht where
  /-- Samen met zijn erf. -/
  | metHetErf
  /-- Los, aan de overige mede-eigenaars. -/
  | aanOverigen
  /-- Los, aan een ander. -/
  | aanBuitenstaander
  deriving DecidableEq, Repr

/-- Art. 5:66 lid 3: een muur die twee gebouwen gemeen hebben, en muren, hekken en heggen tussen erven in een aaneengebouwd gedeelte van een gemeente. -/
@[artikel "5:66" 3]
def OntstaanMandeligheid.zonderUitweg (m : OntstaanMandeligheid) (aaneengebouwdGedeelte : Bool) : Bool := match m with
  | .bestemming .. => false
  | .vrijstaandeAfscheiding .. => aaneengebouwdGedeelte
  | .gemeneMuur _ => true

/-- Art. 5:63 lid 1 en 5:66 lid 1 en 3: is deze overdracht mogelijk? -/
@[artikel "5:63" 1, artikel "5:66" 1, artikel "5:66" 3]
def OntstaanMandeligheid.aandeelOverdraagbaar (m : OntstaanMandeligheid) (aaneengebouwdGedeelte : Bool) : Aandeeloverdracht → Bool
  | .metHetErf => true
  | .aanOverigen => !m.zonderUitweg aaneengebouwdGedeelte
  | .aanBuitenstaander => !m.mandelig

/-- Art. 5:66 lid 2: moeten de anderen meewerken als hij van de onderhoudslasten af wil? Hij betaalt de overdracht en geeft zo nodig een opstalrecht of erfdienstbaarheid, zodat zij de zaak kunnen blijven gebruiken. -/
@[artikel "5:66" 2, artikel "5:66" 3]
def OntstaanMandeligheid.moetenMeewerken (m : OntstaanMandeligheid) (aaneengebouwdGedeelte vanwegeToekomstigeLasten opEigenKosten rechtNodig rechtVerleend : Bool) : Bool :=
  m.aandeelOverdraagbaar aaneengebouwdGedeelte .aanOverigen && vanwegeToekomstigeLasten && opEigenKosten && (!rechtNodig || rechtVerleend)

/-- **Op het platteland kan een eigenaar van zijn helft van de heg af, in de rijtjeswijk nooit.** Aan een vreemde kan hij hem nergens los overdragen. Staat de heg op zijn grond, dan moet hij de buren een recht geven om erbij te kunnen. -/
theorem art5_66_heg (b : Bool) : let heg := OntstaanMandeligheid.vrijstaandeAfscheiding .heg true true
    heg.moetenMeewerken false true true true true = true ∧ heg.moetenMeewerken true true true b b = false ∧ heg.moetenMeewerken false true true true false = false ∧
    heg.aandeelOverdraagbaar b .aanBuitenstaander = false ∧ heg.aandeelOverdraagbaar b .metHetErf = true := by cases b <;> decide

/-! ## Gebruik en onderhoud (art. 5:64, 5:65 en 5:67–5:69) -/

/-- De regels tussen mede-eigenaars van een mandelige zaak. -/
@[artikel "5:69"]
inductive Mandeligheidsregel where
  /-- Art. 5:63: het aandeel zit aan het erf vast en verdeling kan niet. -/
  | onscheidbaarheid
  /-- Art. 5:64. -/
  | toegang
  /-- Art. 5:65. -/
  | onderhoud
  /-- Art. 5:66 lid 1. -/
  | losseOverdracht
  /-- Art. 5:66 lid 2. -/
  | medewerkingAfstand
  /-- Art. 5:67. -/
  | aanbouwen
  /-- Art. 5:68. -/
  | goot
  deriving DecidableEq, Repr

/-- Art. 5:69: geldt de wettelijke regel, naast een beheersregeling volgens art. 3:168? Alleen van art. 5:64, 5:65, 5:66 lid 2, 5:67 en 5:68 kan die afwijken. -/
@[artikel "5:69"]
def Mandeligheidsregel.geldt (m : Mandeligheidsregel) (r : Beheersregeling) (regelingBepaaltAnders : Bool) : Bool := match m with
  | .onscheidbaarheid | .losseOverdracht => true
  | _ => !(r != .geen && regelingBepaaltAnders)

/-- Art. 5:64: moet een mede-eigenaar de anderen toegang tot de mandelige zaak geven? -/
@[artikel "5:64"]
def art5_64_toegang (m : OntstaanMandeligheid) (r : Beheersregeling) (regelingBepaaltAnders : Bool) : Bool := m.mandelig && Mandeligheidsregel.toegang.geldt r regelingBepaaltAnders

/-- Art. 5:65: het deel van onderhoud, reiniging en zo nodig vernieuwing dat een mede-eigenaar draagt, naar zijn aandeel (art. 3:172). `volgensRegeling`: wat een beheersregeling hem laat betalen. -/
@[artikel "5:65"]
def art5_65_bijdrage (g : Deelgenootschap) (kosten : Nat) (d : Deelgenoot) (r : Beheersregeling) (volgensRegeling : Option Nat) : Nat :=
  if Mandeligheidsregel.onderhoud.geldt r volgensRegeling.isSome then g.deel kosten d else volgensRegeling.getD 0

/-- **Buren kunnen afspreken wie de heg knipt, maar niet dat een van hen de muur mag laten verdelen.** Zonder afspraak betaalt ieder zijn deel. -/
theorem art5_69_afspraak : let buren : Deelgenootschap := { deelgenoten := [{ naam := "A" }, { naam := "B" }], goederen := [voorbeeldGrond] }; let afspraak := Beheersregeling.overeenkomst { beheer := [["A"]] }
    art5_65_bijdrage buren 30000 { naam := "A" } .geen none = 15000 ∧ art5_65_bijdrage buren 30000 { naam := "A" } afspraak (some 0) = 0 ∧
    art5_64_toegang (.gemeneMuur true) afspraak true = false ∧ art5_64_toegang (.gemeneMuur true) .geen true = true ∧
    Mandeligheidsregel.onscheidbaarheid.geldt afspraak true = true ∧ Mandeligheidsregel.losseOverdracht.geldt afspraak true = true := by decide

/-- Werk aan de mandelige scheidsmuur (art. 5:67 lid 1 en 5:68). -/
@[artikel "5:67" 1, artikel "5:68"]
inductive Muurwerk where
  /-- Art. 5:67: balken, ribben, ankers en andere werken in de muur; `nadeel`: voor de muur of voor wat er bevoegd aan vastzit. -/
  | inDeMuur (diepte : Nat) (nadeel : Bool)
  /-- Art. 5:68: een goot op de muur; `loostOpBuurerf`: het water komt op het erf van de ander. -/
  | gootErop (breedte : Nat) (loostOpBuurerf : Bool)
  deriving DecidableEq, Repr

/-- Art. 5:67 lid 1 en 5:68: mag een mede-eigenaar dit? Tot de helft van de dikte. -/
@[artikel "5:67" 1, artikel "5:68"]
def Muurwerk.mag (w : Muurwerk) (dikteMuur : Nat) : Bool := match w with
  | .inDeMuur diepte nadeel => decide (2 * diepte ≤ dikteMuur) && !nadeel
  | .gootErop breedte loost => decide (2 * breedte ≤ dikteMuur) && !loost

/-- Art. 5:67 lid 2: kan de ander verlangen dat eerst deskundigen vaststellen hoe het zonder nadeel kan? Alleen bij werk in de muur, vooraf, en niet in een noodgeval. -/
@[artikel "5:67" 2]
def Muurwerk.eerstDeskundigen (w : Muurwerk) (alBegonnen noodgeval : Bool) : Bool := match w with
  | .inDeMuur .. => !alBegonnen && !noodgeval
  | .gootErop .. => false

/-- **Een balk mag tot het hart van de muur en geen millimeter verder**, zodat de buurman aan zijn kant hetzelfde kan doen. Een goot die bij de buren loost mag niet, net als een dak dat daar afwatert (art. 5:52). -/
theorem art5_67_balk (d a b : Nat) (ha : (Muurwerk.inDeMuur a false).mag d = true) (hb : (Muurwerk.inDeMuur b false).mag d = true) : a + b ≤ d ∧ (Muurwerk.inDeMuur 101 false).mag 200 = false ∧
    (Muurwerk.gootErop a true).mag d = Wateraanvoer.dakOpBuurerf.toegestaan none ∧ (Muurwerk.inDeMuur a false).eerstDeskundigen false false = true ∧ (Muurwerk.inDeMuur a false).eerstDeskundigen false true = false := by
  simp only [Muurwerk.mag, Bool.not_false, Bool.and_true, decide_eq_true_eq] at ha hb
  refine ⟨by omega, by decide, by simp [Muurwerk.mag, Wateraanvoer.toegestaan], rfl, rfl⟩

end Wetgeving.BurgerlijkWetboek
