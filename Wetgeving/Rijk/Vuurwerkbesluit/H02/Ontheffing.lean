import Basis.Verwijzing
import Wetgeving.Rijk.Vuurwerkbesluit.H02.Consumentenvuurwerk

/-!
# Vuurwerkbesluit, art. 2.3.2–2.3.2b: de ontheffing van de burgemeester

Bron: BWBR0013360, toestand 1 augustus 2026. <https://wetten.overheid.nl/BWBR0013360/2026-08-01>

Een vereniging of stichting kan ontheffing krijgen van het vuurwerkverbod van art. 9.2.2.1a Wet milieubeheer. Dit bestand
regelt wanneer dat kan, welke afstand en tijd gelden, en wanneer de ontheffing weer wordt ingetrokken.

Van de voorschriften van art. 2.3.2a staan hier die met een getal of tijdstip: lid 1 onder b, lid 2 onder a en b en lid 3
onder a. De andere zijn feiten over het terrein, de personen en de werkwijze.
-/

namespace Wetgeving.Vuurwerkbesluit

/-- De aanvraag om een ontheffing (art. 2.3.2). -/
@[artikel "2.3.2"]
structure Ontheffingsaanvraag where
  /-- a: vereniging of stichting met lokale binding, ingeschreven in het handelsregister. -/
  verenigingOfStichting : Bool
  lokaleBinding : Bool
  inHandelsregister : Bool
  /-- b: naar het oordeel van de burgemeester een afdoende veiligheidsplan, met tekening en overzicht. -/
  veiligheidsplanAfdoende : Bool
  /-- c: het terrein voldoet, deels naar het oordeel van de burgemeester. -/
  terreinGeschikt : Bool
  /-- d: het vuurwerk en het verpakte gewicht in gram. -/
  artikelen : List PyrotechnischArtikel
  gewichtGram : Nat
  /-- e: supervisors en ontbranders, en een telefoonnummer. -/
  supervisors : Nat
  ontbranders : Nat
  telefoonnummer : Bool
  /-- f: het beleid van de burgemeester staat niet in de weg. -/
  beleidLaatToe : Bool

/-- **Art. 2.3.2**: de burgemeester kan de ontheffing "uitsluitend" verlenen als aan alle voorwaarden is voldaan. Ook dan
hoeft het niet. -/
@[artikel "2.3.2"]
def art2_3_2_kanVerlenen (a : Ontheffingsaanvraag) : Bool :=
  (a.verenigingOfStichting && a.lokaleBinding && a.inHandelsregister) && a.veiligheidsplanAfdoende &&
    a.terreinGeschikt &&
    (a.artikelen.all fun x => x.categorie == .f2 && art2_1_1_aangewezen x) && decide (a.gewichtGram ≤ 200000) &&
    (decide (1 ≤ a.supervisors) && decide (a.supervisors ≤ 2) && decide (a.ontbranders ≤ 8) && a.telefoonnummer) &&
    a.beleidLaatToe

/-- Voert de burgemeester het beleid om geen ontheffingen te verlenen, dan kan er geen worden verleend, hoe goed de aanvraag
ook is. Een burger zonder vereniging of stichting krijgt er ook nooit een. -/
theorem art2_3_2_weigeren (a : Ontheffingsaanvraag) (h : a.beleidLaatToe = false ∨ a.verenigingOfStichting = false) :
    art2_3_2_kanVerlenen a = false := by
  rcases h with h | h <;> simp [art2_3_2_kanVerlenen, h]

/-! ## Afstand -/

/-- Art. 1.1.1 lid 5 onder c en d: grondvuurwerk, of luchtvuurwerk met een kaliber in tienden van een millimeter (1 inch is
254). -/
@[artikel "1.1.1" 5]
inductive Vuurwerksoort where
  | grond
  | lucht (kaliber : Nat) (schuinNaarPubliek : Bool)
  deriving DecidableEq, Repr

/-- Art. 2.3.2a lid 1 onder b: alle veiligheidsafstanden in meters die de tekst voor dit vuurwerk noemt. Een lege lijst
betekent: de tekst noemt geen afstand. -/
@[artikel "2.3.2a" 1]
def art2_3_2a_lid1_b_afstanden : Vuurwerksoort → List Nat
  | .grond => [15]
  | .lucht k schuin =>
      ((if k ≤ 254 then [40] else []) ++ (if 254 ≤ k ∧ k < 508 then [60] else [])).map
        fun a => if schuin then a * 3 / 2 else a

/-- De afstand voldoet als zij aan elke genoemde afstand voldoet. Noemt de tekst geen afstand, dan mag het vuurwerk niet:
de voorschriften kennen geen luchtvuurwerk van 2 inch of meer. -/
@[artikel "2.3.2a" 1]
def art2_3_2a_lid1_b_voldoet (v : Vuurwerksoort) (meter : Nat) : Bool :=
  !(art2_3_2a_lid1_b_afstanden v).isEmpty && (art2_3_2a_lid1_b_afstanden v).all (decide <| · ≤ meter)

/-- **Bevinding.** Bij precies 1 inch gelden 40 en 60 meter tegelijk: "tot en met 1 inch" en "vanaf 1 inch". Wie veilig wil
zitten, houdt 60 meter aan. -/
theorem art2_3_2a_precies1Inch :
    art2_3_2a_lid1_b_afstanden (.lucht 254 false) = [40, 60] ∧
      art2_3_2a_lid1_b_voldoet (.lucht 254 false) 40 = false ∧ art2_3_2a_lid1_b_voldoet (.lucht 254 false) 60 = true := by
  decide

/-- Schuin naar het publiek toe wordt 40 meter 60 en 60 meter 90. Grondvuurwerk mag vanaf 15 meter, luchtvuurwerk van 2 inch
helemaal niet. -/
theorem art2_3_2a_afstanden (meter : Nat) :
    art2_3_2a_lid1_b_afstanden (.lucht 200 true) = [60] ∧ art2_3_2a_lid1_b_afstanden (.lucht 300 true) = [90] ∧
      art2_3_2a_lid1_b_voldoet .grond 15 = true ∧ art2_3_2a_lid1_b_voldoet .grond 14 = false ∧
      art2_3_2a_lid1_b_voldoet (.lucht 508 false) meter = false := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  simp [art2_3_2a_lid1_b_voldoet, art2_3_2a_lid1_b_afstanden]

/-! ## Personen en tijd -/

/-- Art. 2.3.2a lid 2 onder a en b: ten hoogste acht ontbranders en ten minste één supervisor, allen ten minste 18 jaar. De
lijsten bevatten leeftijden. -/
@[artikel "2.3.2a" 2]
def art2_3_2a_lid2_personen (ontbranders supervisors : List Nat) : Bool :=
  decide (ontbranders.length ≤ 8) && !supervisors.isEmpty && (ontbranders ++ supervisors).all (18 ≤ ·)

/-- **Bevinding.** Vuurwerk van F2 mag met 16 jaar worden gekocht (art. 2.3.5), maar een ontbrander moet 18 zijn. De grens van
16 jaar heeft voor F2 nog weinig betekenis: aan een particulier mag het toch niet worden verkocht. -/
theorem art2_3_2a_leeftijd :
    art2_3_2a_lid2_personen [16] [40] = false ∧ art2_3_2a_lid2_personen [18] [40] = true ∧
      art2_3_5_minimumleeftijd .f2 = 16 := by decide

/-- Art. 2.3.2a lid 3 onder a: afsteken tussen 31 december 18.00 uur en 1 januari 02.00 uur. -/
@[artikel "2.3.2a" 3]
def art2_3_2a_lid3_a_tijdvak (m : Moment) : Bool :=
  (m.maand == 12 && m.dag == 31 && decide (18 * 60 ≤ m.minuut)) ||
    (m.maand == 1 && m.dag == 1 && decide (m.minuut < 2 * 60))

/-- De tijden sluiten aan: wie mag afsteken, mag het vuurwerk ook nog hebben, en de verkoop is dan voorbij. -/
theorem art2_3_2a_tijdenSluitenAan (m : Moment) (h : art2_3_2a_lid3_a_tijdvak m = true) :
    art1_2_4_lid2_a_tijdvak m = true ∧ art2_3_3_lid2_tijdvak m = false := by
  simp only [art2_3_2a_lid3_a_tijdvak, art1_2_4_lid2_a_tijdvak, art2_3_3_lid2_tijdvak, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at *
  rcases h with ⟨⟨hm, hd⟩, hu⟩ | ⟨⟨hm, hd⟩, hu⟩
  · refine ⟨.inl ⟨⟨hm, hd⟩, by omega⟩, ?_⟩
    simp only [hm, hd, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact .inr (by omega)
  · exact ⟨.inr ⟨⟨hm, hd⟩, by omega⟩, by simp [hm]⟩

/-! ## Intrekken -/

/-- Art. 2.3.2b: waarom een ontheffing kan of moet worden ingetrokken. -/
@[artikel "2.3.2b"]
inductive Intrekkingsgrond where
  /-- Lid 1 onder a: het weer of andere omstandigheden maken veilig afsteken niet zeker. -/
  | omstandigheden
  /-- Lid 1 en 2 onder b: onjuiste gegevens bij de aanvraag. `zeker`: de juiste zouden tot weigering hebben geleid; anders
  hadden zij dat mogelijk gedaan. -/
  | onjuisteGegevens (zeker : Bool)
  /-- Lid 1 en 2 onder c: wijzigingen sinds de aanvraag, met hetzelfde onderscheid. -/
  | wijzigingen (zeker : Bool)
  /-- Lid 2 onder a: een voorschrift is niet nageleefd. -/
  | voorschriftNietNageleefd
  deriving DecidableEq, Repr

/-- Art. 2.3.2b lid 1: de burgemeester moet intrekken; anders mag het (lid 2). -/
@[artikel "2.3.2b"]
def art2_3_2b_verplicht : Intrekkingsgrond → Bool
  | .omstandigheden => true
  | .onjuisteGegevens zeker | .wijzigingen zeker => zeker
  | .voorschriftNietNageleefd => false

/-- Bij een overtreden voorschrift heeft de burgemeester een keuze. Bij gevaarlijk weer niet. -/
theorem art2_3_2b_keuze :
    art2_3_2b_verplicht .voorschriftNietNageleefd = false ∧ art2_3_2b_verplicht .omstandigheden = true := by decide

end Wetgeving.Vuurwerkbesluit
