import Basis.Kalender
import Basis.Verwijzing

/-!
# Verordening Europees Openbaar Ministerie, art. 13, 16 en 17: de aanklagers en hun benoeming

Bron: geconsolideerde tekst van 10 januari 2021 (CELEX 02017R1939-20210110), met de rectificatie van art. 16 lid 3 (PB L 43 van 24 februari
2022). <https://eur-lex.europa.eu/legal-content/NL/TXT/?uri=CELEX:02017R1939-20210110>
-/

namespace Wetgeving.VerordeningEOM

/-- Iemand die een lidstaat voordraagt. -/
@[artikel "16" 1, artikel "17" 2]
structure Kandidaat where
  /-- Art. 16 lid 1 onder a en 17 lid 2: actief lid van het openbaar ministerie of de rechterlijke macht. -/
  actiefLid : Bool
  /-- Onder b: de onafhankelijkheid staat buiten twijfel (open norm). -/
  onafhankelijk : Bool
  /-- Art. 17 lid 2: de nodige kwalificaties en praktische ervaring met het eigen rechtsstelsel. -/
  gekwalificeerd : Bool
  /-- Art. 16 lid 1 onder c: ook benoembaar in een hoge functie, met ervaring in financiële onderzoeken en internationale samenwerking. -/
  geschiktVoorHogeFunctie : Bool
  deriving DecidableEq, Repr

/-- Art. 16 lid 1: voldoet aan de eisen voor Europese aanklager. -/
@[artikel "16" 1]
def Kandidaat.geschiktAlsEuropees (k : Kandidaat) : Bool :=
  k.actiefLid && k.onafhankelijk && k.gekwalificeerd && k.geschiktVoorHogeFunctie

/-- Art. 17 lid 1 en 2: voldoet aan de eisen voor gedelegeerd Europese aanklager; anders kan het college hem afwijzen. -/
@[artikel "17" 1, artikel "17" 2]
def Kandidaat.geschiktAlsGedelegeerd (k : Kandidaat) : Bool := k.actiefLid && k.onafhankelijk && k.gekwalificeerd

/-- Voor het hogere ambt gelden ten minste de eisen van het lagere. -/
theorem Kandidaat.hogerIsStrenger (k : Kandidaat) (h : k.geschiktAlsEuropees = true) : k.geschiktAlsGedelegeerd = true := by
  simp only [geschiktAlsEuropees, Bool.and_eq_true] at h
  simp [geschiktAlsGedelegeerd, h.1.1.1, h.1.1.2, h.1.2]

/-- Art. 16 lid 1: de voordracht van een lidstaat: precies drie geschikte kandidaten, waaruit de Raad kiest (lid 2). -/
@[artikel "16" 1, artikel "16" 2]
def art16_lid1_voordracht (kandidaten : List Kandidaat) : Bool :=
  kandidaten.length == 3 && kandidaten.all (·.geschiktAlsEuropees)

/-- Art. 13 lid 2 en 17 lid 1: de lidstaat draagt gedelegeerden voor; er zijn er ten minste twee per lidstaat. -/
@[artikel "13" 2, artikel "17" 1]
def art17_lid1_voordracht (kandidaten : List Kandidaat) : Bool :=
  2 ≤ kandidaten.length && kandidaten.all (·.geschiktAlsGedelegeerd)

/-- Art. 16 lid 3: de laatste dag van een Europese aanklager: zes jaar, door de Raad te verlengen met ten hoogste drie jaar. Een tweede
termijn is er niet. -/
@[artikel "16" 3]
def art16_lid3_einde (benoemd : Datum) (verlengingJaren : Nat) : Datum := benoemd.plusJaren (6 + min verlengingJaren 3)

/-- Wie op 29 juli 2020 begon, is er uiterlijk op 29 juli 2029 mee klaar, hoe lang de Raad ook wil verlengen. -/
theorem art16_lid3_hoogstensNegen (n : Nat) (h : 3 ≤ n) :
    art16_lid3_einde ⟨2020, 7, 29⟩ n = ⟨2029, 7, 29⟩ ∧ art16_lid3_einde ⟨2020, 7, 29⟩ 0 = ⟨2026, 7, 29⟩ := by
  simp only [art16_lid3_einde, Nat.min_eq_right h]
  decide

/-- Art. 13 lid 1: de gedelegeerd Europese aanklager heeft de bevoegdheden van een nationale aanklager in onderzoek, vervolging en bij de rechter, voor de zaken die hij
zelf begon, die hem zijn toegewezen of die hij overnam. -/
@[artikel "13" 1]
def art13_lid1_bevoegd (zelfIngesteld toegewezen geevoceerd : Bool) : Bool := zelfIngesteld || toegewezen || geevoceerd

end Wetgeving.VerordeningEOM
