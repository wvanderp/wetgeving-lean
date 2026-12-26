import Wetgeving.Rijk.WetboekVanStrafvordering.Boek2.Politierechter
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek4.Jeugdigen
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek6.Taakstraf
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek6.TbsEnIsd

/-!
# Wetboek van Strafvordering, Boek 6, hoofdstuk 6: de rechter over de tenuitvoerlegging
(art. 6:6:1–6:6:7, 6:6:19, 6:6:20 en 6:6:22–6:6:23f)

Art. 6:6:21 staat in `Boek6/Tenuitvoerlegging.lean`.

Bron: BWBR0001903, toestand van 1 juli 2026.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-! ## Procedure (art. 6:6:1–6:6:7) -/

/-- Wie beslist over de tenuitvoerlegging (art. 6:6:1 lid 1–4). -/
@[artikel "6:6:1" 1, artikel "6:6:1" 2, artikel "6:6:1" 3, artikel "6:6:1" 4]
inductive Uitvoeringsrechter where
  | eersteAanleg
  /-- Lid 2: tegelijk met een nieuw feit. -/
  | rechterNieuwFeit
  /-- Lid 3: bij een buitenlandse beslissing ook de rechter die het verlof gaf of waar toezicht wordt gehouden. -/
  | verlofrechter
  deriving DecidableEq, Repr

/-- Art. 6:6:1 lid 1–3: wie mag beslissen? De rechter van een nieuw feit alleen als hij dat tegelijk behandelt; de kantonrechter sinds 1 juli 2025 bovendien
alleen als hij ook over de oude feiten had mogen oordelen. -/
@[artikel "6:6:1" 1, artikel "6:6:1" 2, artikel "6:6:1" 3]
def art6_6_1_bevoegd (tegelijkMetNieuwFeit buitenlandseBeslissing : Bool) (kantonrechter : Bool := false) (bevoegdVoorOudeFeiten : Bool := true) :
    List Uitvoeringsrechter :=
  [.eersteAanleg] ++ (if tegelijkMetNieuwFeit && (!kantonrechter || bevoegdVoorOudeFeiten) then [.rechterNieuwFeit] else []) ++
    if buitenlandseBeslissing then [.verlofrechter] else []

/-- **De kantonrechter kan een voorwaardelijke straf voor een misdrijf dat niet bij hem hoort, niet laten uitvoeren**, ook niet als hij een nieuwe overtreding
van dezelfde persoon behandelt. -/
theorem art6_6_1_kantonrechter (t b : Bool) : (art6_6_1_bevoegd t b true false).contains .rechterNieuwFeit = false := by
  cases t <;> cases b <;> decide

/-- Art. 6:6:1 lid 5–7: een enkelvoudige kamer, tenzij meer dan een jaar vrijheidsbeneming wordt gevorderd (bij een jeugdige meer dan een half jaar), de zaak zich
er niet voor leent, of het nieuwe feit meervoudig dient. In dagen. -/
@[artikel "6:6:1" 5, artikel "6:6:1" 6, artikel "6:6:1" 7]
def art6_6_1_meervoudig (gevorderdeDagen : Nat) (jeugdige rechterVindtNodig nieuwFeitMeervoudig : Bool) : Bool :=
  decide ((if jeugdige then 180 else 360) < gevorderdeDagen) || rechterVindtNodig || nieuwFeitMeervoudig

/-- **Eén rechter kan precies zoveel cel laten uitvoeren als hij zelf mag opleggen.** Sinds 1 juli 2025 ligt de grens gelijk met die van de politierechter
(art. 369: een jaar) en de kinderrechter (art. 495: een half jaar). Daarvoor was een vordering van precies een jaar al te veel. -/
theorem art6_6_1_alsPolitierechter (d : Nat) : art6_6_1_meervoudig d false false false = !art369_magOpleggen d ∧
    art6_6_1_meervoudig d true false false = ({ vrijheidsstraf := d } : Jeugdzaak).meervoudig := by
  have hj : WetboekVanStrafrecht.jaar 1 = 360 := rfl
  have hm : WetboekVanStrafrecht.maand 6 = 180 := rfl
  constructor
  · simp only [art6_6_1_meervoudig, art369_magOpleggen, hj, Bool.false_eq_true, ite_false, Bool.or_false]
    by_cases h : d ≤ 360
    · simp [h, Nat.not_lt.2 h]
    · simp [h, Nat.lt_of_not_le h]
  · simp [art6_6_1_meervoudig, Jeugdzaak.meervoudig, hm]

/-- Art. 6:6:2–6:6:4: de raadsman heeft dezelfde bevoegdheden; oproeping, stukken, getuigen en openbare zitting als in een gewone strafzaak, met een
toegevoegde raadsman. Anonieme getuigen zijn uitgesloten. Lid 4 van art. 6:6:4 noemt art. 278 lid 2; dat was de wens de verdachte te zien, maar is sinds
1 juli 2024 de verschijningsplicht van een gedetineerde verdachte. -/
@[artikel "6:6:2", artikel "6:6:3" 1, artikel "6:6:3" 2, artikel "6:6:3" 3, artikel "6:6:3" 4, artikel "6:6:3" 5, artikel "6:6:3" 6, artikel "6:6:4" 1,
  artikel "6:6:4" 2, artikel "6:6:4" 3, artikel "6:6:4" 4, artikel "6:6:4" 6]
def art6_6_3_raadsmanAanwijzen (heeftRaadsman : Bool) : Bool := !heeftRaadsman

@[artikel "6:6:4" 5, inherit_doc art6_6_3_raadsmanAanwijzen]
def art6_6_4_getuigeToegestaan (identiteitBekend : Bool) : Bool := identiteitBekend

/-- Art. 6:6:5–6:6:7: gemotiveerd, openbaar en meegedeeld; een gewoon rechtsmiddel alleen waar dit hoofdstuk dat noemt; de beroepsrechter kan dadelijke
uitvoerbaarheid schorsen. -/
@[artikel "6:6:5" 1, artikel "6:6:5" 2, artikel "6:6:5" 3, artikel "6:6:6", artikel "6:6:7"]
def art6_6_7_rechtsmiddel (hoofdstukNoemtHet : Bool) : Bool := hoofdstukNoemtHet

/-! ## Proeftijd en voorlopige beslissingen (art. 6:6:19 en 6:6:20) -/

/-- Art. 6:6:19: verlenging van de proeftijd met hoogstens de termijn die maximaal kon worden bepaald; bij jeugdigen eenmaal een jaar. In jaren. -/
@[artikel "6:6:19" 1, artikel "6:6:19" 2, artikel "6:6:19" 3, artikel "6:6:19" 4]
def art6_6_19_verlengen (maximumProeftijd verlenging : Nat) (jeugd alEerderVerlengd : Bool) : Bool :=
  if jeugd then decide (verlenging ≤ 1) && !alEerderVerlengd else decide (verlenging ≤ maximumProeftijd)

/-- **Een proeftijd van drie jaar kan zes jaar worden**: het maximum van art. 14b Sr begrenst de verlenging, niet het totaal. Zo gelezen; een andere lezing
houdt de som binnen het maximum. -/
theorem art6_6_19_verdubbeling : art6_6_19_verlengen 3 3 false false = true := by decide

/-- Art. 6:6:20: de rechter-commissaris beslist binnen drie etmalen; intussen blijft de veroordeelde vast, en die tijd gaat van vervangende hechtenis af. In
uren. -/
@[artikel "6:6:20" 1, artikel "6:6:20" 2, artikel "6:6:20" 3, artikel "6:6:20" 4, artikel "6:6:20" 5, artikel "6:6:20" 6, artikel "6:6:20" 7]
def art6_6_20_opTijd (urenNaVordering : Nat) : Bool := decide (urenNaVordering ≤ 3 * 24)

/-! ## Beroep, cassatie en bezwaar (art. 6:6:22–6:6:23a1) -/

/-- Beslissingen over vrijheidsbeperkende straffen (art. 6:6:20–6:6:22a). -/
@[artikel "6:6:22" 1, artikel "6:6:22a" 1]
inductive Uitvoeringsbeslissing where
  /-- Art. 6:6:20 lid 1 onder a. -/ | voorlopigeTenuitvoerlegging
  /-- Art. 6:6:20 lid 1 onder b en c. -/ | vervangendeHechtenis
  /-- Art. 6:6:21 lid 1, in een uitspraak over een ander feit. -/ | tenuitvoerleggingMetNieuwFeit
  /-- Art. 6:6:21 lid 1, afzonderlijk genomen. -/ | tenuitvoerleggingLos
  deriving DecidableEq, Repr

/-- Art. 6:6:22 lid 1: welke beslissingen kunnen in beroep? -/
@[artikel "6:6:22" 1, artikel "6:6:22" 2, artikel "6:6:22" 3]
def Uitvoeringsbeslissing.beroepOpen : Uitvoeringsbeslissing → Bool
  | .vervangendeHechtenis | .tenuitvoerleggingMetNieuwFeit => true
  | .voorlopigeTenuitvoerlegging | .tenuitvoerleggingLos => false

/-- Art. 6:6:22a: cassatie alleen waar de beslissing meeliep met een ander feit. -/
@[artikel "6:6:22a" 1, artikel "6:6:22a" 2]
def Uitvoeringsbeslissing.cassatieOpen (b : Uitvoeringsbeslissing) : Bool := b == .tenuitvoerleggingMetNieuwFeit

/-- **Wie alsnog zijn voorwaardelijke celstraf moet uitzitten, kan alleen in beroep als hij ook voor een nieuw feit terechtstond.** Overtrad hij enkel een
meldplicht, dan beslist één rechter in enige aanleg (art. 6:6:7). -/
theorem art6_6_22_verschil : Uitvoeringsbeslissing.tenuitvoerleggingMetNieuwFeit.beroepOpen = true ∧
    Uitvoeringsbeslissing.tenuitvoerleggingLos.beroepOpen = false := by decide

/-- Art. 6:6:23: bezwaar tegen omzetting of wijziging van een taakstraf binnen veertien dagen na de betekening; bij gegrondheid bepaalt de rechter uren en
termijn. -/
@[artikel "6:6:23" 1, artikel "6:6:23" 2]
def art6_6_23_bezwaarTot (betekening : Dag) : Dag := uitersteDag betekening 14

/-- Art. 6:6:23a1: de rechter kan de vrijheidsbeperkende maatregel (art. 38v lid 2 Sr) wijzigen. Over opheffen zwijgt het artikel. -/
@[artikel "6:6:23a1"]
def art6_6_23a1_wijzigen (doorRechter : Bool) : Bool := doorRechter

/-! ## Langdurig toezicht (art. 6:6:23a–6:6:23f) -/

/-- Art. 6:6:23a lid 1, 2 en 4 en 6:6:23c lid 2: de vordering uiterlijk dertig dagen voor het einde van tbs, proeftijd, straf of maatregel; later alleen als de
grond pas daarna ontstond. Blijft zij uit, dan vervalt de maatregel van art. 38z Sr. -/
@[artikel "6:6:23a" 1, artikel "6:6:23a" 2, artikel "6:6:23a" 4, artikel "6:6:23c" 2]
def art6_6_23a_ontvankelijk (einde ingediend : Dag) (grondLaterOntstaan : Bool) : Bool := decide (ingediend + 30 ≤ einde) || grondLaterOntstaan

/-- Art. 6:6:23a lid 3 en 6:6:23c lid 3: met advies van de reclassering, en een medische verklaring bij behandeling of opname. -/
@[artikel "6:6:23a" 3, artikel "6:6:23c" 3]
def art6_6_23a_stukken (adviesReclassering behandelingOfOpname medischeVerklaring : Bool) : Bool :=
  adviesReclassering && (!behandelingOfOpname || medischeVerklaring)

/-- Het langdurige toezicht (art. 6:6:23b en 6:6:23c). -/
@[artikel "6:6:23b" 1, artikel "6:6:23b" 5, artikel "6:6:23c" 1]
structure LangdurigToezichtUitvoering where
  gevaarNieuwMisdrijf : Bool
  gevaarBelastendGedrag : Bool
  /-- De eerste periode en de verlengingen, in jaren. -/
  perioden : List Nat
  deriving DecidableEq, Repr

/-- Art. 6:6:23b lid 1–5 en 6:6:23c lid 1: telkens twee, drie, vier of vijf jaar, zolang er gevaar is. -/
@[artikel "6:6:23b" 1, artikel "6:6:23b" 2, artikel "6:6:23b" 3, artikel "6:6:23b" 4, artikel "6:6:23b" 5, artikel "6:6:23b" 6, artikel "6:6:23c" 1,
  artikel "6:6:23c" 4]
def LangdurigToezichtUitvoering.toegestaan (t : LangdurigToezichtUitvoering) : Bool :=
  (t.gevaarNieuwMisdrijf || t.gevaarBelastendGedrag) && t.perioden.all fun p => decide (2 ≤ p) && decide (p ≤ 5)

/-- **Het toezicht kan levenslang duren**: voor elk aantal jaren is er een toegestane reeks verlengingen die langer duurt. -/
theorem LangdurigToezichtUitvoering.onbegrensd (n : Nat) :
    ∃ t : LangdurigToezichtUitvoering, t.toegestaan = true ∧ n < t.perioden.sum := by
  refine ⟨⟨true, false, List.replicate (n + 1) 5⟩, ?_, ?_⟩
  · simp [LangdurigToezichtUitvoering.toegestaan]
  · show n < (List.replicate (n + 1) 5).sum
    induction n with
    | zero => decide
    | succ m ih =>
      rw [List.replicate_succ, List.sum_cons]
      omega

/-- Art. 6:6:23d–6:6:23f: wijzigen of opheffen kan altijd; de maatregel vervalt bij een nieuwe tbs of een nieuwe gevangenisstraf met dezelfde maatregel; beroep
bij het gerechtshof Arnhem-Leeuwarden, maar de beslissing werkt meteen. -/
@[artikel "6:6:23d", artikel "6:6:23e" 1, artikel "6:6:23e" 2, artikel "6:6:23f" 1, artikel "6:6:23f" 2, artikel "6:6:23f" 3]
def art6_6_23e_vervalt (nieuweTbs nieuweGevangenisstraf opnieuwOpgelegd : Bool) : Bool := nieuweTbs || (nieuweGevangenisstraf && opnieuwOpgelegd)

end Wetgeving.WetboekVanStrafvordering
