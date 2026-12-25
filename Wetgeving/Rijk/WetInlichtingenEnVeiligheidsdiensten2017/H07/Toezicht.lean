import Wetgeving.Rijk.WetInlichtingenEnVeiligheidsdiensten2017.H03.Binnentreden
import Wetgeving.Rijk.WetInlichtingenEnVeiligheidsdiensten2017.H07.Commissies

/-!
# Wiv 2017, § 7.2.1, 7.2.2, 7.3 en 7.4: hoe de commissie van toezicht werkt (art. 107–113 en 132–134)

Bron: zie `H01/Begrippen.lean`.
-/

namespace Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017

/-! ## Inlichtingen en getuigen (art. 107–110) -/

/-- Van wie een afdeling iets wil weten. -/
@[artikel "107" 1, artikel "108" 1]
inductive Bevraagde where
  | betrokkenMinister
  | hoofdDienst
  | coordinator
  /-- Wie bij de uitvoering betrokken is. -/
  | betrokkene
  /-- Wie dat is geweest. -/
  | voormaligBetrokkene
  /-- Ieder ander, als getuige of deskundige. -/
  | buitenstaander
  deriving DecidableEq, Repr

/-- Art. 107 lid 1: wie desgevraagd alle inlichtingen geeft en meewerkt, ook zonder oproep als getuige. -/
@[artikel "107" 1]
def Bevraagde.medewerkingsplicht : Bevraagde → Bool
  | .buitenstaander => false
  | _ => true

/-- Art. 107 lid 2: wil de afdeling iets van een oud-betrokkene, dan hoort de minister dat vooraf. -/
@[artikel "107" 2]
def Bevraagde.ministerVoorafInKennis (b : Bevraagde) : Bool := b == .voormaligBetrokkene

/-- Een oud-medewerker moet net zo goed meewerken als wie er nog werkt, maar alleen bij hem hoort de minister het vooraf. -/
theorem art107_oudMedewerker (b : Bevraagde) :
    (b.medewerkingsplicht = true ∧ b.ministerVoorafInKennis = true) ↔ b = .voormaligBetrokkene := by cases b <;> decide

/-- Een oproep als getuige of deskundige (art. 108). -/
@[artikel "108" 1, artikel "108" 2]
structure Oproep where
  noodzakelijk : Bool
  schriftelijk : Bool
  feitenVermeld : Bool
  plaatsTijdEnGevolgen : Bool
  aangetekendOfOntvangstbevestiging : Bool
  deriving DecidableEq, Repr

/-- Art. 108 lid 1 en 2. De feiten staan er "zo veel als mogelijk" in. -/
@[artikel "108" 1, artikel "108" 2]
def Oproep.wettelijk (o : Oproep) : Bool :=
  o.noodzakelijk && o.schriftelijk && o.feitenVermeld && o.plaatsTijdEnGevolgen && o.aangetekendOfOntvangstbevestiging

/-- Art. 108 lid 3 en 4: moet de opgeroepene zelf komen? Een minister mag zich laten vertegenwoordigen. -/
@[artikel "108" 3, artikel "108" 4]
def Oproep.moetVerschijnen (o : Oproep) (b : Bevraagde) : Bool := o.wettelijk && b != .betrokkenMinister

/-- Art. 108 lid 6: laten halen door de openbare macht kan bij wie wettelijk is opgeroepen en wegbleef. -/
@[artikel "108" 6]
def Oproep.magLatenHalen (o : Oproep) (b : Bevraagde) (verschenen : Bool) : Bool := o.moetVerschijnen b && !verschenen

/-- **Een minister wordt niet opgehaald, het hoofd van zijn dienst wel.** -/
theorem art108_minister (o : Oproep) (h : o.wettelijk = true) :
    o.magLatenHalen .betrokkenMinister false = false ∧ o.magLatenHalen .hoofdDienst false = true := by
  simp [Oproep.magLatenHalen, Oproep.moetVerschijnen, h]

/-- Waarom iemand zwijgt. -/
@[artikel "108" 5, artikel "108" 7]
inductive Zwijggrond where
  /-- Lid 7: ambts- of beroepsgeheim; `alsZodanig`: de wetenschap is hem als zodanig toevertrouwd. -/
  | beroepsgeheim (alsZodanig : Bool)
  /-- De geheimhouding van art. 135; een getuigende ambtenaar heeft anders ontheffing nodig (art. 136 lid 2). -/
  | geheimhoudingWiv
  /-- Art. 107 lid 3: de inlichtingen moeten bij de afdeling blijven. -/
  | alleenVoorAfdeling
  deriving DecidableEq, Repr

/-- Art. 107 lid 3 en 108 lid 5 en 7: mag de bevraagde om deze reden zwijgen? Art. 107 lid 3 laat alleen markeren, niet
weigeren. -/
@[artikel "107" 3, artikel "108" 5, artikel "108" 7]
def Zwijggrond.gerechtvaardigd : Zwijggrond → Bool
  | .beroepsgeheim a => a
  | _ => false

/-- **Tegenover de toezichthouder is er geen staatsgeheim.** Een ambtenaar heeft geen ontheffing van de ministers nodig om te
verklaren; hoe geheim iets is, geeft alleen reden om het te markeren. -/
theorem geenGeheimVoorToezicht : Zwijggrond.geheimhoudingWiv.gerechtvaardigd = false ∧
    Zwijggrond.alleenVoorAfdeling.gerechtvaardigd = false := by decide

/-- Art. 109 en 110: wanneer een getuige of deskundige aan de slag kan. De eed kan alleen aan getuigen worden opgelegd; een
deskundige is onpartijdig en werkt naar beste weten. -/
@[artikel "109" 1, artikel "109" 2, artikel "110" 1, artikel "110" 2]
def art109_magOptreden (deskundige onpartijdig eedBevolen afgelegd : Bool) : Bool :=
  if deskundige then onpartijdig else !eedBevolen || afgelegd

theorem art109_eed (o : Bool) : art109_magOptreden false o true false = false ∧
    art109_magOptreden true true true false = true := by cases o <;> decide

/-- Art. 111: de commissie mag alle plaatsen betreden, maar een woning alleen met toestemming van de bewoner. -/
@[artikel "111"]
def art111_toegang (redelijkerwijsNodig woning toestemmingBewoner : Bool) : Bool :=
  redelijkerwijsNodig && (!woning || toestemmingBewoner)

/-- **De dienst komt verder dan zijn toezichthouder.** Een dienst kan met een machtiging een woning in zonder dat de bewoner
het weet (art. 58); de commissie die dat controleert, kan dat nooit. -/
theorem art111_woning (n : Bool) :
    art111_toegang n true false = false ∧ (Betreding.mk .doorzoeken true true true (some .minister)).toegestaan = true := by
      cases n <;> decide

/-! ## Onderzoek en rapport (art. 112 en 113) -/

/-- Wie een onderzoek van de afdeling toezicht begint (art. 97 lid 3 onder a en 112). -/
@[artikel "112" 1, artikel "112" 2]
inductive Aanleiding where
  | eigenBeweging | tweedeKamer | eersteKamer | minister | burger
  deriving DecidableEq, Repr

/-- Art. 112 lid 1 en 2: `some true`: grondslag voor een onderzoek. Een verzoek van een Kamer is genoeg; art. 112 noemt de
minister niet. "Kan" laat de afdeling de keuze. -/
@[artikel "112" 1, artikel "112" 2]
def Aanleiding.genoemd : Aanleiding → Bool
  | .eigenBeweging | .tweedeKamer | .eersteKamer => true
  | _ => false

/-- Een toezichtsonderzoek. -/
@[artikel "112" 3, artikel "113"]
structure Toezichtsonderzoek where
  aanleiding : Aanleiding
  /-- Art. 112 lid 3: vooraf gemeld aan de minister en een of beide Kamers. -/
  aangekondigd : Bool
  /-- Art. 113 lid 2: de minister kon reageren op de bevindingen. -/
  ministerKonReageren : Bool
  /-- Wat van art. 12 lid 3 in het openbare rapport staat. -/
  afgeschermdeGegevens : List Afgeschermd := []
  /-- Art. 113 lid 4: ontvangen door de minister. -/
  naarMinister : Dag
  /-- Art. 113 lid 5: gezonden aan beide Kamers, met zijn reactie. -/
  naarKamers : Dag
  deriving DecidableEq, Repr

/-- Art. 113 lid 5: "binnen zes weken". De wet zegt niet waarna; we tellen vanaf de toezending aan de minister (lid 4). -/
@[artikel "113" 4, artikel "113" 5]
def art113_lid5_uiterlijk (naarMinister : Dag) : Dag := naarMinister + weken 6

@[artikel "112" 1, artikel "112" 3, artikel "113" 1, artikel "113" 2, artikel "113" 3, artikel "113" 5]
def Toezichtsonderzoek.inOrde (t : Toezichtsonderzoek) : Bool :=
  t.aanleiding.genoemd && t.aangekondigd && t.ministerKonReageren &&
    (t.afgeschermdeGegevens.all fun g => art12_magMeedelen (some g) .openbaar) &&
    decide (t.naarKamers ≤ art113_lid5_uiterlijk t.naarMinister)

/-- **De minister kan een rapport niet in de la leggen.** Is het zes weken na ontvangst niet bij de Kamers, dan is de wet
geschonden. Geheime gegevens krijgen de Kamers hooguit vertrouwelijk. -/
theorem art113_zesWeken (t : Toezichtsonderzoek) (h : t.inOrde = true) :
    t.naarKamers ≤ t.naarMinister + 42 ∧ t.afgeschermdeGegevens = [] := by
  simp only [Toezichtsonderzoek.inOrde, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.2, ?_⟩
  cases hl : t.afgeschermdeGegevens with
  | nil => rfl
  | cons a l => rw [hl] at h; simp [art12_magMeedelen] at h

/-! ## Jaarverslag en gegevens bij de commissie (art. 35 lid 3, 132–134) -/

/-- Art. 132 (via art. 35 lid 3 ook voor de toetsingscommissie): het openbare jaarverslag van een commissie. -/
@[artikel "35" 3, artikel "132" 1, artikel "132" 2]
def commissieverslagInOrde (overJaar : Nat) (uitgebracht : Datum) (afgeschermd : List Afgeschermd)
    (aanKamersEnMinisters algemeenVerkrijgbaar : Bool) : Bool :=
  jaarverslagOpTijd overJaar uitgebracht && (afgeschermd.all fun g => art12_magMeedelen (some g) .openbaar) &&
    aanKamersEnMinisters && algemeenVerkrijgbaar

/-- De diensten en hun toezichthouders hebben dezelfde datum en dezelfde grenzen. Is het verslag van een dienst goed, dan mag
een commissie over dat jaar op dezelfde dag dezelfde gegevens publiceren. -/
theorem art132_zelfdeAlsArt12 (j : Jaarverslag) (h : j.inOrde = true) :
    commissieverslagInOrde j.overJaar j.uitgebracht j.afgeschermdeGegevens true true = true := by
  simp only [Jaarverslag.inOrde, Bool.and_eq_true] at h
  simp only [commissieverslagInOrde, Bool.and_eq_true]
  exact ⟨⟨⟨h.1.1.1, h.2⟩, trivial⟩, trivial⟩

/-- Art. 35 lid 3 en 133 lid 1 en 2: gegevens die een dienst aan een commissie gaf, zijn daar niet op te vragen. -/
@[artikel "35" 3, artikel "133" 1, artikel "133" 2]
def art133_verzoekToewijsbaar (vanDienstOntvangen : Bool) : Option Bool := if vanDienstOntvangen then some false else none

/-- **De toezichthouder is geen achterdeur.** Een verzoek om dienstgegevens bij de commissie wordt altijd geweigerd, ook als
de dienst zelf ze op grond van art. 82 zou moeten geven. -/
theorem art133_geenAchterdeur (l : List Onderzoeksgegeven) (dag : Dag) (hn : l ≠ []) (h : ∀ g ∈ l, g.vrij dag = true) :
    art82_antwoord l dag = none ∧ art133_verzoekToewijsbaar true = some false := ⟨art82_oud l dag hn h, rfl⟩

end Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017
