import argparse
from collections import Counter
import io
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import tempfile

from pdf import pdf_chunks, pdf_text


def main() -> int:
    parser = argparse.ArgumentParser(description='Counts-only scan of an archived component in a temporary repo')
    parser.add_argument('--git-dir', type=Path, required=True)
    parser.add_argument('--revision', required=True)
    parser.add_argument('--gitleaks', required=True)
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(prefix='publication-smoke-') as temporary:
        repo = Path(temporary) / 'repo'
        repo.mkdir()
        archive = subprocess.run(['git', '--git-dir', str(args.git_dir), 'archive', args.revision, 'axiom-smt'],
                                 capture_output=True, check=True)
        with tarfile.open(fileobj=io.BytesIO(archive.stdout)) as source:
            source.extractall(repo, filter='data')
        env = {key: value for key, value in os.environ.items() if not key.startswith('GIT_')}
        env.pop('DENY_TERMS', None)
        for role in ('AUTHOR', 'COMMITTER'):
            env['GIT_' + role + '_NAME'] = 'Synthetic Scan'
            env['GIT_' + role + '_EMAIL'] = 'synthetic' + '@example.org'
        env['GIT_CONFIG_NOSYSTEM'] = '1'
        env['GIT_CONFIG_GLOBAL'] = os.devnull
        for command in (['init', '-q'], ['add', '.'], ['commit', '-qm', 'Synthetic archive']):
            subprocess.run(['git', '-C', str(repo), *command], env=env, capture_output=True, check=True)
        result = subprocess.run([sys.executable, str(here / 'scan.py'), 'full', '--repo', str(repo),
                                 '--generic-only', '--gitleaks', args.gitleaks],
                                env=env, capture_output=True, text=True)
        lines = result.stdout.splitlines()
        findings = [line for line in lines if re.search(r':\d+: ', line)]
        fleet = 'axiom-smt/tools/bench/evidence/qf_uf_frozen_fleet_60_1200_6892_rows.tsv.gz'
        paper = 'axiom-smt/tools/submission/system-description.pdf'
        print('scan exit:', result.returncode)
        print('total findings:', len(findings))
        print('frozen-fleet findings:', sum(line.startswith(fleet + ':') for line in findings))
        pdf_findings = [line for line in findings if line.startswith(paper + ':')]
        print('PDF findings:', len(pdf_findings))
        print('PDF finding counts:', dict(Counter(line.rsplit(': ', 1)[-1] for line in pdf_findings)))
        chunks = pdf_chunks((repo / paper).read_bytes())
        extracted = '\n'.join(pdf_text(chunk) for chunk in chunks if b'BT' in chunk)
        title_word = 'SMT'
        found = title_word.casefold() in extracted.casefold()
        print('PDF title word:', title_word if found else 'NOT FOUND')
        if result.returncode != 1 or not found or not any(line.startswith(fleet + ':') for line in findings):
            print('smoke failed; raw scan output suppressed')
            return 1
    return 0


if __name__ == '__main__':
    sys.exit(main())
